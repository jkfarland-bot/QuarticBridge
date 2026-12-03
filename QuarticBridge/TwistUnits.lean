module

public import QuarticBridge.Bridge

@[expose] public section

/-!
# The twists of `β` by even characters of `2`-power conductor are units at `2`

Let `p ≡ 5 (mod 8)`, `χ` quartic, `M = 2^N` with `N ≥ 2`. Let `R` be a commutative ring,
`ι : ℤ[i] →+* R`, `π ∈ R`, and `ψ` a function on residues modulo `M` that vanishes on even residues,
is even (`ψ(M - r) = ψ(r)`), and satisfies `π ∣ ψ(r) - 1` for odd `r`; suppose `π ∣ 1 + ι(i)`. Then
`∑_{a < Mp} ι(χ(a)) ψ(a mod M) a = 2 M p u` with `π ∣ u - 1` (`twist_unit`).

For an even Dirichlet character `ψ` of conductor `2^N`, `N ≥ 4`, with values in `ℤ[ζ]`,
`ζ = ψ(5)` a primitive `2^{N-2}`-th root of unity, take `R = ℤ[ζ] ⊇ ℤ[i]` and `π = ζ - 1`, the prime
above `2`: then `B_{1,χψ} = 2u` with `u ≡ 1 (mod π)`, so `B_{1,χψ}/2` is a unit at `2` (Paper V,
Theorem unit; with the relative class number formula this gives Part D, item D3). For `N = 3` take
`R = ℤ[i]`, `π = 1 + i`.

The proof uses the measure values `μ(r) = ∑_{j<p} j χ(r + Mj)`, which are divisible by `p`, even in
`r`, and sum over odd `r` to `p (1 - χ(2)) β`.
-/

namespace QuarticBridge

open Finset
open BandParity (k t T Q kappa)

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- Block decomposition with the modulus first: `∑_{a < Mn} F a = ∑_{j < n} ∑_{r < M} F (Mj + r)`. -/
lemma sum_range_blocks' {A : Type*} [AddCommMonoid A] (M n : ℕ) (F : ℕ → A) :
    ∑ a ∈ range (M * n), F a = ∑ j ∈ range n, ∑ r ∈ range M, F (M * j + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

omit hp in
/-- Pairing on `range (2L)`: if `g 0 = g L = 0` and `g (2L - r) = g r` for `0 < r < 2L`, then
`∑_{r < 2L} g r = 2 ∑_{r < L} g r`. -/
lemma sum_range_pair_even {A : Type*} [AddCommMonoid A] (L : ℕ) (g : ℕ → A) (h0 : g 0 = 0)
    (hL : g L = 0) (hrefl : ∀ r, 0 < r → r < 2 * L → g (2 * L - r) = g r) :
    ∑ r ∈ range (2 * L), g r = 2 • ∑ r ∈ range L, g r := by
  rw [two_mul, sum_range_add, two_nsmul]
  congr 1
  rw [← sum_range_reflect]
  have h1 : ∑ j ∈ range L, g (L + (L - 1 - j)) = ∑ j ∈ range L, g (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show L + (L - 1 - j) = 2 * L - (j + 1) by omega, hrefl _ (by omega) (by omega)]
  rw [h1]
  have h2 := sum_range_succ' g L
  rw [sum_range_succ, hL, add_zero, h0, add_zero] at h2
  exact h2.symm

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (hp8 : p % 8 = 5) (hp5 : 5 < p)
include hχ hp8 hp5

/-- Translation by an affine bijection: for `p ∤ M`,
`∑_{j < p} G(r + Mj) = ∑_{x ∈ ℤ/p} G(x)`. -/
lemma sum_affine (N r : ℕ) {A : Type*} [AddCommMonoid A] (G : ZMod p → A) :
    ∑ j ∈ range p, G ((r + 2 ^ N * j : ℕ) : ZMod p) = ∑ x : ZMod p, G x := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hM : (2 : ZMod p) ^ N ≠ 0 := pow_ne_zero _ h2
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ ((2 : ZMod p) ^ N) hM).trans (Equiv.addLeft (r : ZMod p))
  have he : ∀ x, e x = (r : ZMod p) + 2 ^ N * x := fun x => rfl
  rw [← Fintype.sum_equiv e (fun x => G (e x)) G (fun x => rfl), sum_zmod_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [he]; push_cast; rfl

/-- `∑_{j<p} χ(r + 2^N j) = 0`. -/
lemma sum_chi_affine (N r : ℕ) : ∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) = 0 := by
  rw [sum_affine hχ hp8 hp5 N r (fun x => χ x)]
  apply MulChar.sum_eq_zero_of_ne_one
  intro h1; rw [h1, orderOf_one] at hχ; norm_num at hχ

/-- The measure value `μ(r) = ∑_{j<p} j χ(r + 2^N j)`. -/
def mu (χ : MulChar (ZMod p) GaussianInt) (N r : ℕ) : GaussianInt :=
  ∑ j ∈ range p, (j : GaussianInt) * χ ((r + 2 ^ N * j : ℕ) : ZMod p)

/-- `∑_{j<p} χ(r + 2^N j) (r + 2^N j) = 2^N μ(r)`. -/
lemma sum_block_eq_mu (N r : ℕ) :
    ∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) * ((r + 2 ^ N * j : ℕ) : GaussianInt) =
      2 ^ N * mu χ N r := by
  have h0 := sum_chi_affine hχ hp8 hp5 N r
  rw [mu, mul_sum]
  have : ∀ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) * ((r + 2 ^ N * j : ℕ) : GaussianInt) =
      (r : GaussianInt) * χ ((r + 2 ^ N * j : ℕ) : ZMod p) +
        2 ^ N * ((j : GaussianInt) * χ ((r + 2 ^ N * j : ℕ) : ZMod p)) := by
    intro j _; push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add]

/-- `p ∣ μ(r)`. -/
lemma p_dvd_mu (N r : ℕ) : (p : GaussianInt) ∣ mu χ N r := by
  -- `2^N μ(r) = ∑ χ(y_j) y_j` with `y_j = r + 2^N j`, and `y = p ⌊y/p⌋ + ⟨y⟩`
  have hsplit : 2 ^ N * mu χ N r =
      p * ∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) * (((r + 2 ^ N * j) / p : ℕ) : GaussianInt) +
        ∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) *
          ((((r + 2 ^ N * j : ℕ) : ZMod p).val : ℕ) : GaussianInt) := by
    rw [← sum_block_eq_mu hχ hp8 hp5, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := Nat.div_add_mod (r + 2 ^ N * j) p
    have hy : ((r + 2 ^ N * j : ℕ) : GaussianInt) =
        p * (((r + 2 ^ N * j) / p : ℕ) : GaussianInt) + (((r + 2 ^ N * j) % p : ℕ) : GaussianInt) := by
      exact_mod_cast this.symm
    rw [ZMod.val_natCast, hy]; ring
  have hT : ∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) *
      ((((r + 2 ^ N * j : ℕ) : ZMod p).val : ℕ) : GaussianInt) = T χ := by
    rw [sum_affine hχ hp8 hp5 N r (fun x => χ x * ((x.val : ℕ) : GaussianInt)), T]
  rw [hT, BandParity.T_eq' hχ hp5] at hsplit
  have hdvd : (p : GaussianInt) ∣ 2 ^ N * mu χ N r := by
    rw [hsplit, ← mul_add]; exact dvd_mul_right _ _
  -- `p` is odd, so it is prime to `2^N`
  rw [show (p : GaussianInt) = ((p : ℤ) : GaussianInt) by push_cast; rfl, Zsqrtd.intCast_dvd] at hdvd ⊢
  have hcop : IsCoprime (p : ℤ) (2 ^ N) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_two_right]
    exact Int.odd_iff.2 (by exact_mod_cast (show p % 2 = 1 by omega))
  have h2N : (2 : GaussianInt) ^ N = ((2 ^ N : ℤ) : GaussianInt) := by push_cast; rfl
  have hre : (2 ^ N * mu χ N r).re = 2 ^ N * (mu χ N r).re := by
    rw [h2N, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  have him : (2 ^ N * mu χ N r).im = 2 ^ N * (mu χ N r).im := by
    rw [h2N, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  rw [hre, him] at hdvd
  exact ⟨hcop.dvd_of_dvd_mul_left hdvd.1, hcop.dvd_of_dvd_mul_left hdvd.2⟩

/-- `μ(2^N - r) = μ(r)` for `r ≤ 2^N`. -/
lemma mu_reflect (N r : ℕ) (hr : r ≤ 2 ^ N) : mu χ N (2 ^ N - r) = mu χ N r := by
  have hodd : χ (-1) = -1 := BandParity.quartic_apply_neg_one χ hχ hp8
  have h0 := sum_chi_affine hχ hp8 hp5 N r
  rw [mu, ← sum_range_reflect]
  have : ∀ j ∈ range p, ((p - 1 - j : ℕ) : GaussianInt) *
      χ ((2 ^ N - r + 2 ^ N * (p - 1 - j) : ℕ) : ZMod p) =
      -((p : GaussianInt) - 1) * χ ((r + 2 ^ N * j : ℕ) : ZMod p) +
        (j : GaussianInt) * χ ((r + 2 ^ N * j : ℕ) : ZMod p) := by
    intro j hj
    have hj' := mem_range.1 hj
    have hcast : ((2 ^ N - r + 2 ^ N * (p - 1 - j) : ℕ) : ZMod p) = -1 * ((r + 2 ^ N * j : ℕ) : ZMod p) := by
      have : 2 ^ N - r + 2 ^ N * (p - 1 - j) + (r + 2 ^ N * j) = 2 ^ N * p := by
        have h1 : 2 ^ N * (p - 1 - j) + 2 ^ N * j + 2 ^ N = 2 ^ N * p := by
          rw [← mul_add, ← mul_add_one]; congr 1; omega
        omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod p)) this
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero] at h2
      push_cast at h2 ⊢
      linear_combination h2
    rw [hcast, map_mul, hodd, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add]
  rfl

/-- `∑_{r < 2^N, r odd} μ(r) = p (1 - χ(2)) β`, for `N ≥ 1`. -/
lemma sum_odd_mu (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ range (2 ^ N), (if r % 2 = 1 then mu χ N r else 0) =
      p * ((1 - χ 2) * beta χ) := by
  -- the odd part of `∑_{a < 2^N p} χ(a) a`
  have hall := sum_range_mul_chi_mul hχ (2 ^ N)
  obtain ⟨L, hL⟩ : ∃ L, 2 ^ N = 2 * L := ⟨2 ^ (N - 1), by
    rw [← pow_succ']; congr 1; omega⟩
  have hhalf := sum_range_mul_chi_mul hχ L
  -- split into even and odd
  rw [hL, show p * (2 * L) = 2 * (L * p) by ring, sum_range_two_mul] at hall
  have hev : ∑ j ∈ range (L * p), χ ((2 * j : ℕ) : ZMod p) * ((2 * j : ℕ) : GaussianInt) =
      2 * χ 2 * (L * T χ) := by
    calc ∑ j ∈ range (L * p), χ ((2 * j : ℕ) : ZMod p) * ((2 * j : ℕ) : GaussianInt)
        = ∑ j ∈ range (L * p), 2 * χ 2 * (χ (j : ZMod p) * (j : GaussianInt)) := by
          refine sum_congr rfl fun j _ => ?_
          push_cast; rw [map_mul]; ring
      _ = 2 * χ 2 * (L * T χ) := by rw [← mul_sum, mul_comm L p, hhalf]
  rw [sum_add_distrib, hev] at hall
  -- the odd part through the blocks
  have hodd : ∑ j ∈ range (L * p), χ ((2 * j + 1 : ℕ) : ZMod p) * ((2 * j + 1 : ℕ) : GaussianInt) =
      2 ^ N * ∑ r ∈ range (2 ^ N), (if r % 2 = 1 then mu χ N r else 0) := by
    have h1 : ∑ j ∈ range (L * p), χ ((2 * j + 1 : ℕ) : ZMod p) * ((2 * j + 1 : ℕ) : GaussianInt) =
        ∑ a ∈ range (2 ^ N * p), (if a % 2 = 1 then χ (a : ZMod p) * (a : GaussianInt) else 0) := by
      rw [hL, show 2 * L * p = 2 * (L * p) by ring, sum_range_two_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
    rw [h1, sum_range_blocks', sum_comm, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have hpar : ∀ j, (2 ^ N * j + r) % 2 = r % 2 := by
      intro j; rw [hL, mul_assoc]; omega
    simp only [hpar]
    split_ifs
    · rw [← sum_block_eq_mu hχ hp8 hp5]
      exact sum_congr rfl fun j _ => by rw [add_comm]
    · simp
  rw [hodd] at hall
  have hT := BandParity.T_eq' hχ hp5
  have hM : (2 : GaussianInt) ^ N ≠ 0 := pow_ne_zero _ (by decide)
  have key : (2 : GaussianInt) ^ N * (∑ r ∈ range (2 ^ N), (if r % 2 = 1 then mu χ N r else 0) -
      p * ((1 - χ 2) * beta χ)) = 0 := by
    have hLc : ((2 * L : ℕ) : GaussianInt) = 2 ^ N := by rw [← hL]; push_cast; rfl
    rw [hT] at hall
    have hb : (k χ : GaussianInt) + BandParity.gi * (t χ) = beta χ := by
      ext <;> simp [beta, BandParity.gi]
    rw [hb] at hall
    have h2L : (2 : GaussianInt) ^ N = 2 * (L : GaussianInt) := by rw [← hLc]; push_cast; ring
    rw [h2L] at hall ⊢
    push_cast at hall
    linear_combination hall
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hM)

/-- `μ(r)/p`. -/
def muN (χ : MulChar (ZMod p) GaussianInt) (N r : ℕ) : GaussianInt :=
  ⟨(mu χ N r).re / p, (mu χ N r).im / p⟩

lemma mu_eq_p_mul (N r : ℕ) : mu χ N r = p * muN χ N r := by
  obtain ⟨c, hc⟩ := p_dvd_mu hχ hp8 hp5 N r
  have hpos : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hre : (mu χ N r).re = p * c.re := by rw [hc]; simp
  have him : (mu χ N r).im = p * c.im := by rw [hc]; simp
  rw [hc]; congr 1
  ext
  · simp only [muN]; rw [hc] at hre him ⊢; rw [hre, Int.mul_ediv_cancel_left _ hpos]
  · simp only [muN]; rw [hc] at hre him ⊢; rw [him, Int.mul_ediv_cancel_left _ hpos]

/-- **Twist units.** With `M = 2^N`, `N ≥ 2`, and `ψ`, `π`, `ι` as in the module docstring,
`∑_{a < Mp} ι(χ(a)) ψ(a mod M) a = 2 M p u` for some `u` with `π ∣ u - 1`. -/
theorem twist_unit {R : Type*} [CommRing R] (ι : GaussianInt →+* R) (π : R) (N : ℕ) (hN : 2 ≤ N)
    (ψ : ℕ → R) (hψ0 : ∀ r < 2 ^ N, r % 2 = 0 → ψ r = 0)
    (hψrefl : ∀ r, 0 < r → r < 2 ^ N → ψ (2 ^ N - r) = ψ r)
    (hψ1 : ∀ r < 2 ^ N, r % 2 = 1 → π ∣ ψ r - 1) (hi : π ∣ 1 + ι BandParity.gi) :
    ∃ u : R, ∑ a ∈ range (2 ^ N * p), ι (χ (a : ZMod p)) * ψ (a % 2 ^ N) * (a : R) =
      2 * 2 ^ N * p * u ∧ π ∣ u - 1 := by
  obtain ⟨L, hL⟩ : ∃ L, 2 ^ N = 2 * L := ⟨2 ^ (N - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hLeven : L % 2 = 0 := by
    have : 2 ^ N = 4 * 2 ^ (N - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega
  -- the sum through the blocks
  have hS : ∑ a ∈ range (2 ^ N * p), ι (χ (a : ZMod p)) * ψ (a % 2 ^ N) * (a : R) =
      2 ^ N * p * ∑ r ∈ range (2 ^ N), ψ r * ι (muN χ N r) := by
    rw [sum_range_blocks', sum_comm, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have hmod : ∀ j, (2 ^ N * j + r) % 2 ^ N = r := by
      intro j; rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
    have h1 : ∑ j ∈ range p, ι (χ ((2 ^ N * j + r : ℕ) : ZMod p)) * ψ ((2 ^ N * j + r) % 2 ^ N) *
        ((2 ^ N * j + r : ℕ) : R) =
        ψ r * ι (∑ j ∈ range p, χ ((r + 2 ^ N * j : ℕ) : ZMod p) * ((r + 2 ^ N * j : ℕ) : GaussianInt)) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hmod, map_mul ι, map_natCast ι, add_comm (2 ^ N * j) r]; ring
    rw [h1, sum_block_eq_mu hχ hp8 hp5, mu_eq_p_mul hχ hp8 hp5, map_mul, map_mul, map_pow,
      map_natCast, map_ofNat]
    ring
  -- pairing: the sum over `r < 2L` is twice the sum over `r < L`
  set g : ℕ → R := fun r => ψ r * ι (muN χ N r) with hg
  have hmuN_refl : ∀ r, r ≤ 2 ^ N → muN χ N (2 ^ N - r) = muN χ N r := by
    intro r hr
    have h1 := mu_reflect hχ hp8 hp5 N r hr
    rw [mu_eq_p_mul hχ hp8 hp5, mu_eq_p_mul hχ hp8 hp5] at h1
    have hpne : (p : GaussianInt) ≠ 0 := by
      intro h; have := congrArg Zsqrtd.re h; simp at this; exact hp.out.ne_zero this
    exact mul_left_cancel₀ hpne h1
  have hpair : ∑ r ∈ range (2 ^ N), g r = 2 * ∑ r ∈ range L, g r := by
    rw [hL, sum_range_pair_even L g, two_nsmul, two_mul]
    · simp [hg, hψ0 0 (by positivity) rfl]
    · have hpos : 0 < 2 ^ N := by positivity
      simp [hg, hψ0 L (by omega) hLeven]
    · intro r hr0 hr
      simp only [hg]
      rw [← hL] at hr ⊢
      rw [hψrefl r hr0 hr, hmuN_refl r hr.le]
  set u := ∑ r ∈ range L, g r with hu
  refine ⟨u, by rw [hS, hpair]; ring, ?_⟩
  -- `u ≡ ι(z₀)` with `z₀ = ∑_{r < L, r odd} μ(r)/p`
  set z0 : GaussianInt := ∑ r ∈ range L, (if r % 2 = 1 then muN χ N r else 0) with hz0
  have hu_z0 : π ∣ u - ι z0 := by
    rw [hu, hz0, map_sum, ← sum_sub_distrib]
    refine dvd_sum fun r hrL => ?_
    have hrL' := mem_range.1 hrL
    simp only [hg]
    by_cases hr : r % 2 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ← sub_one_mul]; exact dvd_mul_of_dvd_left (hψ1 r (by omega) hr) _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), hψ0 r (by omega) (by omega), map_zero]; simp
  -- `2 z₀ = (1 - χ(2)) β`
  have h2z0 : 2 * z0 = (1 - χ 2) * beta χ := by
    have hsum := sum_odd_mu hχ hp8 hp5 N (by omega)
    have hpairZ : ∑ r ∈ range (2 ^ N), (if r % 2 = 1 then muN χ N r else 0) = 2 * z0 := by
      rw [hL, sum_range_pair_even L _ (by simp) (by simp [hLeven]), two_nsmul, two_mul]
      intro r hr0 hr
      rw [← hL] at hr ⊢
      have hpar : (2 ^ N - r) % 2 = r % 2 := by rw [hL]; omega
      rw [hpar, hmuN_refl r hr.le]
    have hpne : (p : GaussianInt) ≠ 0 := by
      intro h; have := congrArg Zsqrtd.re h; simp at this; exact hp.out.ne_zero this
    apply mul_left_cancel₀ hpne
    rw [← hsum, ← hpairZ, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · exact (mu_eq_p_mul hχ hp8 hp5 N r).symm
    · simp
  -- `z₀ ≡ 1 (mod λ)`
  have hz0lam : lam ∣ z0 - 1 := by
    rw [lam_dvd_iff, norm_eq']
    obtain ⟨a, ha⟩ := BandParity.odd_k' hχ hp8 hp5
    obtain ⟨b, hb⟩ := BandParity.odd_t' hχ hp8 hp5
    have hre := congrArg Zsqrtd.re h2z0
    have him := congrArg Zsqrtd.im h2z0
    rcases BandParity.quartic_apply_two χ hχ hp8 with h2 | h2 <;>
      rw [h2] at hre him <;> simp [beta, BandParity.gi] at hre him <;>
      · have hA := QuarterSumLadder.sq_mod_two (z0.re - 1)
        have hB := QuarterSumLadder.sq_mod_two z0.im
        have e1 : (z0 - 1).re = z0.re - 1 := by simp
        have e2 : (z0 - 1).im = z0.im := by simp
        rw [e1, e2]
        generalize (z0.re - 1) ^ 2 = A at hA ⊢
        generalize z0.im ^ 2 = B at hB ⊢
        omega
  obtain ⟨w, hw⟩ := hz0lam
  have hz0π : π ∣ ι z0 - 1 := by
    have : ι z0 - 1 = (1 + ι BandParity.gi) * ι w := by
      rw [← map_one ι, ← map_sub, hw, map_mul, lam, map_add]; rfl
    rw [this]; exact dvd_mul_of_dvd_left hi _
  have := dvd_add hu_z0 hz0π
  simpa using this

/-- **The case `N = 3`**: `β₃ = B_{1,χχ₈} = 2u` with `u ≡ 1 (mod 1 + i)`, so `N(β₃/2)` is odd. -/
theorem beta3_half_unit (hpin : χ 2 = BandParity.gi) : ∃ u, beta3 χ = 2 * u ∧ lam ∣ u - 1 := by
  obtain ⟨u, hu, hπ⟩ := twist_unit hχ hp8 hp5 (RingHom.id GaussianInt) lam 3 (by norm_num)
    (fun r => (tbl8 r : GaussianInt))
    (by intro r hr h; interval_cases r <;> simp_all [tbl8])
    (by intro r h0 hr; interval_cases r <;> rfl)
    (by
      intro r hr h
      interval_cases r <;> simp_all [tbl8]
      · exact ⟨QuarterSumLadder.gi - 1, by ext <;> simp [lam, QuarterSumLadder.gi]⟩
      · exact ⟨QuarterSumLadder.gi - 1, by ext <;> simp [lam, QuarterSumLadder.gi]⟩)
    (dvd_refl _)
  refine ⟨u, ?_, hπ⟩
  have hb := (bridge hχ hp8 hp5 hpin).2
  have hS : twistSum8 χ = 2 * 2 ^ 3 * p * u := by
    rw [← hu, twistSum8]
    refine sum_congr rfl fun a _ => ?_
    simp [chi8]
  rw [hS] at hb
  have hpne : (8 * p : GaussianInt) ≠ 0 := by
    intro h; have := congrArg Zsqrtd.re h; simp at this; exact hp.out.ne_zero this
  apply mul_left_cancel₀ hpne
  linear_combination -hb

end Quartic

end QuarticBridge
