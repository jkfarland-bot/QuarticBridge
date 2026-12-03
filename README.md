# QuarticBridge

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774720.svg)](https://doi.org/10.5281/zenodo.24774720)

Lean 4 / Mathlib formalization of the elementary results of Parts C and D of J. S. Farland's series on
quartic characters: the weight-two transfer for the even quartic class (Paper IV) and the
eighth-interval bridge, the next bits and the twist units for the odd quartic class (Paper V). It
continues [QuarterSumLadder](https://github.com/jkfarland-bot/Quartersumladder) (Paper IV) and
[BandParity](https://github.com/jkfarland-bot/Bandparity) (Paper I), whose developments are copied
unchanged into `QuarterSumLadder/` and `BandParity/`.

Registered with Palomar as **PALOMAR-2026-12-03-000099** (version 1.0.2, commit
e36b7d46a9afd5179f844c31f1a9a97abaebbbe6).

## Part A: the even class (`p ≡ 1 (mod 8)`)

`χ` is a quartic character modulo `p` with values in `ℤ[i]`, so `χ` is even and `w = χ(2) = ±1`.
`B_{2,χ} = c₀ + i c₁`, `Ω = ∑_{0<n<p/4} χ(n)`, `Q₁ = ∑_{0<n<p/4} χ(n) n`, `λ = 1 + i`. By the relative
class number formula `h⁻(K) = 2N(Ω)` for the imaginary cyclic quartic field `K` of conductor `4p`
(quoted, not formalized).

- `weight_two_moment_identity`: `(7 + 2w) B_{2,χ} = 4 (p Ω - 4 Q₁)`.
- `quarter_moment_mod_lambda`: `Q₁ ≡ Q(Q+1)/2 (mod λ)`, so `λ ∣ Q₁ ⟺ p ≡ 1 (mod 16)`.
- `weight_two_transfer`: for `5 ≤ j ≤ 9`, `2^j ∣ N(B_{2,χ}) ⟺ 2^(j-4) ∣ N(Ω)`, that is
  `min(v_λ(B_{2,χ}), 9) = min(v_λ(Ω) + 4, 9)`.
- `weight_two_fifth_bit`: if `16 ∣ N(Ω)` then `16 ∣ c₀`, `16 ∣ c₁`, and
  `32 ∣ N(Ω) ⟺ c₀ ≡ c₁ (mod 32)`; with the class number formula, given `32 ∣ h⁻(K)`,
  `64 ∣ h⁻(K) ⟺ c₀ ≡ c₁ (mod 32)`.

## Part B: the odd class (`p ≡ 5 (mod 8)`, `p > 5`)

`χ` is the quartic character with `χ(2) = i`, `β = B_{1,χ} = k + i t`, `F₀ = ∑_{0<n<p/8} χ(n)`, `χ₈` the
even character of conductor `8` and `β₃ = B_{1,χχ₈}`.

- `eighth_interval_bridge`: `β₃ = (1 - i) β + 4i (β + F₀)`, with `∑_{a<8p} χ(a) χ₈(a) a = 8p β₃`.
- `eighth_interval_bit`: for `p ≡ 5 (mod 16)`, `8 ∣ β₃ - (1 - i) β ⟺ 2 ∣ β + F₀ ⟺` the number of
  quadratic residues in `(0, p/8)` is odd.
- `eighth_interval_next_bit`: if `2 ∣ β + F₀`, then `λ³ ∣ β + F₀ - 2 ⟺ Re((1+i)F₀) ≡ Q - κ (mod 4)`.
- `cross_level_identity`: `p ∣ ∑_{m<p} (m/p) m²` and `2k = p⁻¹ ∑_{m<p} (m/p) m² - ∑_{m<p} (m/p) ⌊m²/p⌋`.
- `twist_units`: for a commutative ring `R`, `ι : ℤ[i] →+* R`, `π ∈ R` with `π ∣ 1 + ι(i)`, `N ≥ 2`, and
  `ψ` on residues modulo `2^N` that vanishes on even residues, is even, and has `π ∣ ψ(r) - 1` for odd
  `r`: `∑_{a < 2^N p} ι(χ(a)) ψ(a) a = 2^{N+1} p u` with `π ∣ u - 1`. For an even Dirichlet character
  `ψ` of conductor `2^N` and `π = ζ - 1` in `ℤ[ζ]`, this says `B_{1,χψ}/2` is a unit at `2`; with the
  relative class number formula (not formalized) it gives `v₂(h⁻(K_n)) ≤ 1` along the cyclotomic
  `ℤ₂`-extension of `K_p`.
- `beta3_half_lambda_unit`: the case `N = 3`: `β₃ = 2u` with `u ≡ 1 (mod 1 + i)`.
- `beta_coordinates_odd`: `k` and `t` are odd.
- `lambda_pow_dvd_iff`: `λ^j ∣ z ⟺ 2^j ∣ N(z)`.

The bridge is proved without the 2-adic measure: reindexing `a ↦ ⟨p - 8a⟩` modulo `8p` turns `F₀`
into the sum of `χ(c) c` over `c ≡ 5 (mod 8)`, `4·[c ≡ 5] = [c odd] + χ₋₄(c) - χ₋₈(c) - χ₈(c)`, and
the two even twists vanish by reflection.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

No `sorry`, no `native_decide`. Every result depends only on `propext`, `Classical.choice` and
`Quot.sound`. The export of `Solution` is accepted by the Lean kernel, nanoda and con-ron.

## Scope and limitations

- Valuations are stated as divisibility of norms; `lambda_pow_dvd_iff` links the two.
- Class numbers, `K₂` and Iwasawa invariants are not formalized. `N(Ω)` stands for `h⁻(K)/2`, `κ` is the
  Legendre sum over `(0, p/4)`, and the residue count is stated with the Legendre symbol.
- `β₃` and `B_{2,(·/p)}` are defined with integer division; exactness is proved.
- `twist_units` is stated abstractly; its reading for Dirichlet characters of `2`-power conductor is
  documented, not formalized.
- Not formalized: the 2-adic measure and the power series `U(T)` of Paper V and the statements about its
  coefficient `u₁`; the weight congruences and the exact valuation theorem; the level-eight congruence;
  the Fitting ideal (item D4); the `K₂` readings of items C1 and C2; certificates, conjectures and data.

## Sources and novelty

The results are stated and proved in the companion paper
([10.5281/zenodo.24775177](https://doi.org/10.5281/zenodo.24775177)), which has the literature account and
a table matching its results to the Lean names; they are the elementary results added to Papers IV and V
of the author's series. The range evaluations behind the bridge are classical: Barkan's half and quarter
sums (C. R. Acad. Sci. Paris 281, 1975), Hudson and Williams (Math. Comp. 39, 1982), and Szmidt,
Urbanowicz and Zagier (Acta Arith. 71, 1995). For them this repository offers the reindexing, uniform in
`r`, as the route from the interval `(0, p/r)` to a residue class, and a machine-checked proof at `r = 8`.
The transfer law and the fifth bit were not found in the sources searched. Novelty is claimed only
relative to that search. The developments of QuarterSumLadder and BandParity are reused unchanged;
ConjCoord, by the same author, proves the class number congruence that turns `eighth_interval_bit` into
Paper V's Conjecture coord.

## Authorship

The mathematics and the statements are the author's, who chose the scope. The Lean code was drafted
and repaired with the help of an AI system (Claude, Anthropic) and is checked by the kernels named
above; the elementary proofs of the bridge and of the twist units were found by Claude during the
formalization. No external referee has reviewed the formalization. Apache License 2.0.

## Citation

Cite all versions with [10.5281/zenodo.24774720](https://doi.org/10.5281/zenodo.24774720), or v1.0.0 with
[10.5281/zenodo.24774721](https://doi.org/10.5281/zenodo.24774721). `CITATION.cff` has the full entry.
The Palomar registration is PALOMAR-2026-12-03-000099.

The companion paper, *The eighth-interval bridge and the weight-two transfer for quartic characters,
formalized in Lean*, is [10.5281/zenodo.24775177](https://doi.org/10.5281/zenodo.24775177) (v1.0:
[10.5281/zenodo.24775178](https://doi.org/10.5281/zenodo.24775178)).
