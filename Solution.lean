module

public import QuarticBridge

public section

/-!
# Proved solution

Each declaration below has exactly the statement of its counterpart in `Challenge.lean` and is
proved from the development in `QuarticBridge/`. The definitions used in the statements come from
`QuarterSumLadder/` (`gi`, `fiber`, `U`, `c0`, `c1`, `B2`, `R`, `Omega`, `Q`), `BandParity/` (the
instance `neZero_of_fact_prime`, `gi`, `cosetSum`, `S`, `k`, `t`, `Q`, `kappa`) and `QuarticBridge/`
(`lam`, `Q1`, `tbl8`, `chi8`, `beta`, `F0`, `twistSum8`, `beta3`), and are compared with the copies
in `Challenge.lean`.
-/

namespace QuarticBridge

open Finset

/-! ### Statements -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- `λ^j ∣ z ↔ 2^j ∣ N(z)`, so that `v_λ(z) = v₂(N z)`. -/
theorem lambda_pow_dvd_iff (j : ℕ) (z : GaussianInt) : lam ^ j ∣ z ↔ (2 : ℤ) ^ j ∣ z.norm := lam_pow_dvd_iff j z

/-! #### Part A: the even class -/

/-- **The weight-two identity** (C1): `(7 + 2w) B_{2,χ} = 4 (p Ω - 4 Q₁)`. -/
theorem weight_two_moment_identity {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) :
    (7 + 2 * χ 2) * QuarterSumLadder.B2 χ =
      4 * ((p : GaussianInt) * QuarterSumLadder.Omega χ - 4 * Q1 χ) := weight_two_identity hp8 hχ

/-- `Q₁ ≡ Q(Q+1)/2 (mod λ)`, so `λ ∣ Q₁ ↔ p ≡ 1 (mod 16)`. -/
theorem quarter_moment_mod_lambda {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) :
    lam ∣ Q1 χ - ((QuarterSumLadder.Q p * (QuarterSumLadder.Q p + 1) / 2 : ℕ) : GaussianInt) ∧
      (lam ∣ Q1 χ ↔ p % 16 = 1) := ⟨Q1_mod_lam hp8 hχ, lam_dvd_Q1_iff hp8 hχ⟩

/-- **The transfer law** (C1): for `5 ≤ j ≤ 9`, `2^j ∣ N(B_{2,χ}) ↔ 2^(j-4) ∣ N(Ω)`; that is,
`min(v_λ(B_{2,χ}), 9) = min(v_λ(Ω) + 4, 9)`. -/
theorem weight_two_transfer {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) (j : ℕ) (hj5 : 5 ≤ j) (hj9 : j ≤ 9) :
    (2 : ℤ) ^ j ∣ (QuarterSumLadder.B2 χ).norm ↔ (2 : ℤ) ^ (j - 4) ∣ (QuarterSumLadder.Omega χ).norm :=
  transfer hp8 hχ j hj5 hj9

/-- **The fifth bit** (C2): if `16 ∣ N(Ω)` (`32 ∣ h⁻(K)`), then `16 ∣ c₀`, `16 ∣ c₁`, and
`32 ∣ N(Ω)` (`64 ∣ h⁻(K)`) if and only if `c₀ ≡ c₁ (mod 32)`. -/
theorem weight_two_fifth_bit {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) (h16 : (16 : ℤ) ∣ (QuarterSumLadder.Omega χ).norm) :
    (16 : ℤ) ∣ QuarterSumLadder.c0 χ ∧ (16 : ℤ) ∣ QuarterSumLadder.c1 χ ∧
      ((32 : ℤ) ∣ (QuarterSumLadder.Omega χ).norm ↔
        QuarterSumLadder.c0 χ ≡ QuarterSumLadder.c1 χ [ZMOD 32]) := fifth_bit hp8 hχ h16

/-! #### Part B: the odd class -/

/-- **The eighth-interval bridge** (Paper V, Lemma bridge): `β₃ = (1 - i) β + 4i (β + F₀)`, and
`∑_{a<8p} χ(a) χ₈(a) a = 8p β₃`. -/
theorem eighth_interval_bridge {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) :
    beta3 χ = (1 - BandParity.gi) * beta χ + 4 * BandParity.gi * (beta χ + F0 χ) ∧
      twistSum8 χ = 8 * p * beta3 χ := bridge hχ hp8 hp5 hpin

/-- **The eighth-interval bit** (Paper V, Theorem firstbit (ii) ⟺ (iii)): for `p ≡ 5 (mod 16)`,
`8 ∣ β₃ - (1 - i) β ↔ 2 ∣ β + F₀ ↔` the number of quadratic residues in `(0, p/8)` is odd. -/
theorem eighth_interval_bit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) (hp16 : p % 16 = 5) :
    ((8 : GaussianInt) ∣ beta3 χ - (1 - BandParity.gi) * beta χ ↔ (2 : GaussianInt) ∣ beta χ + F0 χ) ∧
      ((2 : GaussianInt) ∣ beta χ + F0 χ ↔
        Odd ((range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ legendreSym p n = 1)).card) := eighth_bit_legendre hχ hp8 hp5 hpin hp16

/-- **The next bit** (Part D, item D2, elementary core): if `2 ∣ β + F₀`, then
`λ³ ∣ β + F₀ - 2 ↔ Re((1+i)F₀) ≡ Q - κ (mod 4)`. -/
theorem eighth_interval_next_bit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi)
    (h2 : (2 : GaussianInt) ∣ beta χ + F0 χ) :
    lam ^ 3 ∣ beta χ + F0 χ - 2 ↔ (F0 χ).re - (F0 χ).im ≡ BandParity.Q p - BandParity.kappa p [ZMOD 4] :=
  third_bit hχ hp8 hp5 hpin h2

/-- **The cross-level identity** (Paper V, Theorem crosslevel at level four): `p` divides
`∑_{m<p} (m/p) m²`, and `2k = p⁻¹ ∑_{m<p} (m/p) m² - ∑_{m<p} (m/p) ⌊m²/p⌋`. -/
theorem cross_level_identity {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) :
    (p : ℤ) ∣ ∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2 ∧
      2 * BandParity.k χ = (∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2) / p -
        ∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) := cross_level hχ hp8 hp5

/-- **Twist units** (Paper V, Theorem unit; the input to Part D, item D3). Let `M = 2^N`, `N ≥ 2`,
`R` a commutative ring, `ι : ℤ[i] →+* R`, `π ∈ R`, and `ψ` a function on residues modulo `M` that
vanishes on even residues, satisfies `ψ(M - r) = ψ(r)`, and has `π ∣ ψ(r) - 1` for odd `r`; suppose
`π ∣ 1 + ι(i)`. Then `∑_{a<Mp} ι(χ(a)) ψ(a mod M) a = 2Mp u` with `π ∣ u - 1`. For an even
character `ψ` of conductor `2^N` with values in `ℤ[ζ]` and `π = ζ - 1` this says
`B_{1,χψ} = 2u` with `u` a unit at the prime above `2`. -/
theorem twist_units {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (hp8 : p % 8 = 5)
    (hp5 : 5 < p) {R : Type*} [CommRing R] (ι : GaussianInt →+* R) (π : R) (N : ℕ) (hN : 2 ≤ N)
    (ψ : ℕ → R) (hψ0 : ∀ r < 2 ^ N, r % 2 = 0 → ψ r = 0)
    (hψrefl : ∀ r, 0 < r → r < 2 ^ N → ψ (2 ^ N - r) = ψ r)
    (hψ1 : ∀ r < 2 ^ N, r % 2 = 1 → π ∣ ψ r - 1) (hi : π ∣ 1 + ι BandParity.gi) :
    ∃ u : R, ∑ a ∈ range (2 ^ N * p), ι (χ (a : ZMod p)) * ψ (a % 2 ^ N) * (a : R) =
      2 * 2 ^ N * p * u ∧ π ∣ u - 1 := twist_unit hχ hp8 hp5 ι π N hN ψ hψ0 hψrefl hψ1 hi

/-- **The case `N = 3`**: `β₃ = 2u` with `u ≡ 1 (mod 1 + i)`, so `N(β₃/2)` is odd. -/
theorem beta3_half_lambda_unit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) :
    ∃ u, beta3 χ = 2 * u ∧ lam ∣ u - 1 := beta3_half_unit hχ hp8 hp5 hpin

/-- **`h⁻(K_p)` is odd, in Bernoulli form**: `k` and `t` are odd. -/
theorem beta_coordinates_odd {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) : Odd (BandParity.k χ) ∧ Odd (BandParity.t χ) := ⟨BandParity.odd_k' hχ hp8 hp5, BandParity.odd_t' hχ hp8 hp5⟩

end QuarticBridge
