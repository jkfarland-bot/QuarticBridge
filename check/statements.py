#!/usr/bin/env python3
"""Numerical check of every statement in Challenge.lean.

Exact integer arithmetic. Gaussian integers are pairs (re, im). For each prime p in range the
script builds the quartic characters modulo p from a primitive root and checks:

Part A (p = 1 mod 8, both quartic characters):
  weight_two_moment_identity, quarter_moment_mod_lambda, weight_two_transfer (j = 5..9),
  weight_two_fifth_bit.
Part B (p = 5 mod 8, p > 5, the character with chi(2) = i):
  eighth_interval_bridge, eighth_interval_bit (p = 5 mod 16), eighth_interval_next_bit,
  cross_level_identity (both quartic characters), beta3_half_lambda_unit, beta_coordinates_odd,
  and twist_units for the even characters of conductor 16 and 32 (N = 4, 5) in Z[x]/(x^m + 1),
  m = 2^(N-3), zeta = x, i = x^(m/2), pi = x - 1 (reduction mod (x - 1, 2) is the coefficient sum
  mod 2).
lambda_pow_dvd_iff is checked on all z with |re|, |im| <= 40 and j <= 8.

Usage: python3 check/statements.py [bound]   (default bound 20000)
"""
import sys


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def primitive_root(p):
    fac, m, d = [], p - 1, 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g


UNITS = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def gscale(c, a):
    return (c * a[0], c * a[1])


def norm(a):
    return a[0] * a[0] + a[1] * a[1]


def lam_pow_dvd(j, z):
    """(1+i)^j | z, by repeated exact division."""
    for _ in range(j):
        if (z[0] - z[1]) % 2:
            return False
        z = ((z[0] + z[1]) // 2, (z[1] - z[0]) // 2)
    return True


def quartic_chars(p):
    g = primitive_root(p)
    ind = [0] * p
    x = 1
    for e in range(p - 1):
        ind[x] = e
        x = x * g % p
    out = []
    for s in (1, 3):
        tab = [(0, 0)] + [UNITS[(s * ind[n]) % 4] for n in range(1, p)]
        out.append(tab)
    return out


def legendre(n, p):
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def tbl8(r):
    return {1: 1, 7: 1, 3: -1, 5: -1}.get(r, 0)


fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def part_a(p):
    Q = (p - 1) // 4
    for chi in quartic_chars(p):
        w = chi[2][0]
        B = (0, 0)
        for m in range(1, p):
            B = gadd(B, gscale(m * m, chi[m]))
        check(B[0] % p == 0 and B[1] % p == 0, f"A integrality p={p}")
        B = (B[0] // p, B[1] // p)
        Om = (0, 0)
        Q1 = (0, 0)
        for n in range(1, p):
            if 4 * n < p:
                Om = gadd(Om, chi[n])
                Q1 = gadd(Q1, gscale(n, chi[n]))
        lhs = gmul((7 + 2 * w, 0), B)
        rhs = gscale(4, gsub(gscale(p, Om), gscale(4, Q1)))
        check(lhs == rhs, f"weight_two_moment_identity p={p}")
        check(lam_pow_dvd(1, gsub(Q1, (Q * (Q + 1) // 2, 0))), f"quarter_moment_mod_lambda (1) p={p}")
        check(lam_pow_dvd(1, Q1) == (p % 16 == 1), f"quarter_moment_mod_lambda (2) p={p}")
        for j in range(5, 10):
            check((norm(B) % 2 ** j == 0) == (norm(Om) % 2 ** (j - 4) == 0), f"transfer p={p} j={j}")
        if norm(Om) % 16 == 0:
            ok = B[0] % 16 == 0 and B[1] % 16 == 0
            ok = ok and ((norm(Om) % 32 == 0) == ((B[0] - B[1]) % 32 == 0))
            check(ok, f"fifth_bit p={p}")


def twist_check(p, chi, N):
    """twist_units for every even primitive-or-not psi of conductor 2^N with psi(5) = zeta^s."""
    M = 2 ** N
    m = 2 ** (N - 3)
    lg = {}
    x = 1
    for e in range(M // 4):
        lg[x] = e
        x = x * 5 % M
    for s in range(M // 4):
        co = [0] * m
        for a in range(1, M * p):
            if a % 2 == 0 or a % p == 0:
                continue
            r = a % M
            e = lg[r] if r % 4 == 1 else lg[M - r]
            j = UNITS.index(chi[a % p])
            ex = (s * e + j * (m // 2)) % (2 * m)
            sg = 1
            if ex >= m:
                ex -= m
                sg = -1
            co[ex] += sg * a
        if any(c % (2 * M * p) for c in co):
            return False
        u = [c // (2 * M * p) for c in co]
        if sum(u) % 2 != 1:
            return False
    return True


def part_b(p):
    Q = (p - 1) // 4
    chis = quartic_chars(p)
    chi = [c for c in chis if c[2] == (0, 1)][0]
    beta = (0, 0)
    for a in range(1, p):
        beta = gadd(beta, gscale(a, chi[a]))
    beta = (beta[0] // p, beta[1] // p)
    k, t = beta
    check(k % 2 == 1 and t % 2 == 1, f"beta_coordinates_odd p={p}")
    F0 = (0, 0)
    for n in range(1, p):
        if 8 * n < p:
            F0 = gadd(F0, chi[n])
    S8 = (0, 0)
    for a in range(1, 8 * p):
        S8 = gadd(S8, gscale(tbl8(a % 8) * a, chi[a % p]))
    check(S8[0] % (8 * p) == 0 and S8[1] % (8 * p) == 0, f"bridge exactness p={p}")
    b3 = (S8[0] // (8 * p), S8[1] // (8 * p))
    z = gadd(beta, F0)
    rhs = gadd(gmul((1, -1), beta), gmul((0, 4), z))
    check(b3 == rhs, f"eighth_interval_bridge p={p}")
    check(b3[0] % 2 == 0 and b3[1] % 2 == 0 and lam_pow_dvd(1, gsub((b3[0] // 2, b3[1] // 2), (1, 0))),
          f"beta3_half_lambda_unit p={p}")
    two_dvd = z[0] % 2 == 0 and z[1] % 2 == 0
    if p % 16 == 5:
        d = gsub(b3, gmul((1, -1), beta))
        q = sum(1 for n in range(1, p) if 8 * n < p and legendre(n, p) == 1)
        check(((d[0] % 8 == 0 and d[1] % 8 == 0) == two_dvd) and (two_dvd == (q % 2 == 1)),
              f"eighth_interval_bit p={p}")
    if two_dvd:
        kappa = sum(legendre(n, p) for n in range(1, p) if 4 * n < p)
        lhs = lam_pow_dvd(3, gsub(z, (2, 0)))
        rhs = (F0[0] - F0[1] - (Q - kappa)) % 4 == 0
        check(lhs == rhs, f"eighth_interval_next_bit p={p}")
    for c in chis:
        kk = 0
        for a in range(1, p):
            kk += a * c[a][0]
        kk //= p
        s2 = sum(legendre(m_, p) * m_ * m_ for m_ in range(p))
        fl = sum(legendre(m_, p) * (m_ * m_ // p) for m_ in range(p))
        check(s2 % p == 0 and 2 * kk == s2 // p - fl, f"cross_level_identity p={p}")
    if p < 700:
        for N in (4, 5):
            check(twist_check(p, chi, N), f"twist_units p={p} N={N}")


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for re_ in range(-40, 41):
        for im_ in range(-40, 41):
            for j in range(9):
                check(lam_pow_dvd(j, (re_, im_)) == (norm((re_, im_)) % 2 ** j == 0),
                      f"lambda_pow_dvd_iff {re_},{im_},{j}")
    na = nb = 0
    for p in primes_upto(bound):
        if p % 8 == 1:
            part_a(p)
            na += 1
        elif p % 8 == 5 and p > 5:
            part_b(p)
            nb += 1
    print(f"Part A: {na} primes p = 1 mod 8 below {bound}, both quartic characters")
    print(f"Part B: {nb} primes p = 5 mod 8, 5 < p < {bound}; twist_units at N = 4, 5 for p < 700")
    if fails:
        print(f"{len(fails)} FAILURES, first: {fails[:5]}")
        sys.exit(1)
    print("all statements hold")


if __name__ == "__main__":
    main()
