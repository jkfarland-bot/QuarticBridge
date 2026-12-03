module

public import Mathlib

@[expose] public section

/-!
# The weight-two transfer and the eighth-interval bridge: statements

This file is the statement surface for the Palomar registry. It restates, with their exact library
definitions, the objects the results are about, and states each result with `sorry`. `Solution.lean`
proves every statement below with the same name and type, using the development in `QuarticBridge/`
(and the copies of the earlier developments `QuarterSumLadder/` and `BandParity/`).

**Part A** (`p ≡ 1 (mod 8)`, `χ` quartic, so even, `w = χ(2) = ±1`). `B_{2,χ} = c₀ + i c₁`,
`Ω = ∑_{0<n<p/4} χ(n)` (as the quarter counts `R₀ - R₂ + i (R₁ - R₃)`), `Q₁ = ∑_{0<n<p/4} χ(n) n`,
`λ = 1 + i`, and `z.norm = z.re² + z.im²`. By the relative class number formula `h⁻(K) = 2 N(Ω)` for
the imaginary cyclic quartic field `K` of conductor `4p` (not formalized).

**Part B** (`p ≡ 5 (mod 8)`, `p > 5`, `χ` quartic with `χ(2) = i`, so odd). `β = B_{1,χ} = k + i t`
(coset sums of the band-parity development), `F₀ = ∑_{0<n<p/8} χ(n)`, `χ₈` the even character of
conductor `8` and `β₃ = B_{1,χχ₈} = (8p)⁻¹ ∑_{a<8p} χ(a) χ₈(a) a`; `Q = (p - 1)/4` and
`κ = ∑_{0<n<p/4} (n/p)` (which is `h(-4p)/2` by Dirichlet's formula; not used).
-/

/-! ### Definitions from `QuarterSumLadder` -/

namespace QuarterSumLadder

open Finset

/-- The Gaussian unit `i`. -/
def gi : GaussianInt := ⟨0, 1⟩

section Defs

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The class `D_z = {x : χ(x) = z}`. -/
def fiber (χ : MulChar (ZMod p) GaussianInt) (z : GaussianInt) : Finset (ZMod p) :=
  univ.filter fun x => χ x = z

/-- `U_z = ∑_{x ∈ D_z} ⟨x⟩²`. -/
def U (χ : MulChar (ZMod p) GaussianInt) (z : GaussianInt) : ℤ :=
  ∑ x ∈ fiber χ z, (x.val : ℤ) ^ 2

/-- The real coordinate `c₀ = (U₁ - U₋₁)/p` of `B_{2,χ}`. -/
def c0 (χ : MulChar (ZMod p) GaussianInt) : ℤ := (U χ 1 - U χ (-1)) / p

/-- The imaginary coordinate `c₁ = (U_i - U_{-i})/p` of `B_{2,χ}`. -/
def c1 (χ : MulChar (ZMod p) GaussianInt) : ℤ := (U χ gi - U χ (-gi)) / p

/-- `B_{2,χ} = c₀ + i c₁`. -/
def B2 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt := ⟨c0 χ, c1 χ⟩

/-- The quarter count `R_r = #{0 < n < p/4 : χ(n) = i^r}`. -/
def R (χ : MulChar (ZMod p) GaussianInt) (r : ℕ) : ℕ :=
  ((range p).filter fun n => 0 < n ∧ 4 * n < p ∧ χ (n : ZMod p) = gi ^ r).card

/-- The quarter sum `Ω = R₀ - R₂ + i (R₁ - R₃) = ∑_{0 < n < p/4} χ(n)`. -/
def Omega (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ⟨(R χ 0 : ℤ) - R χ 2, (R χ 1 : ℤ) - R χ 3⟩

/-- `Q = (p - 1)/4`. -/
def Q (p : ℕ) : ℕ := (p - 1) / 4

end Defs

end QuarterSumLadder

/-! ### Definitions from `BandParity` -/

namespace BandParity

open Finset

/-- A prime is nonzero, as an instance. With this named instance, `Fintype (ZMod p)` and
similar instances use a constant applied to variables, which Lean does not abstract into a
file-local auxiliary lemma, so the definitions below elaborate identically in every file. -/
instance neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- The Gaussian unit `i`. -/
def gi : GaussianInt := ⟨0, 1⟩

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- `∑_{n : χ n = z} n` over least nonnegative residues. -/
def cosetSum (χ : MulChar (ZMod p) GaussianInt) (z : GaussianInt) : ℤ :=
  ∑ n ∈ univ.filter (fun n : ZMod p => χ n = z), (n.val : ℤ)

/-- The normalized coset sum `S_z = (1/p) ∑_{n ∈ C_z} n`. -/
def S (χ : MulChar (ZMod p) GaussianInt) (z : GaussianInt) : ℤ := cosetSum χ z / p

/-- The real coordinate `k = S₀ - S₂`. -/
def k (χ : MulChar (ZMod p) GaussianInt) : ℤ := S χ 1 - S χ (-1)

/-- The imaginary coordinate `t = S₁ - S₃`. -/
def t (χ : MulChar (ZMod p) GaussianInt) : ℤ := S χ gi - S χ (-gi)

/-- `Q = (p - 1)/4`. -/
def Q (p : ℕ) : ℤ := ((p - 1) / 4 : ℕ)

/-- `κ = ∑_{0 < n < p/4} (n/p)`. -/
def kappa (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 4 * n < p), legendreSym p n

end Prime

end BandParity

/-! ### Definitions of this development -/

namespace QuarticBridge

open Finset

/-- `λ = 1 + i`. -/
def lam : GaussianInt := 1 + QuarterSumLadder.gi

section Defs

variable {p : ℕ} [hp : Fact p.Prime]

/-- The first moment of the quarter sum, `Q₁ = ∑_{0 < n < p/4} χ(n) n`. -/
def Q1 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 4 * n < p), χ (n : ZMod p) * (n : GaussianInt)

/-- Values of `χ₈`, the even character of conductor `8`, on residues modulo `8`. -/
def tbl8 : ℕ → ℤ
  | 1 => 1 | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0

/-- `χ₈(a)`, the even Dirichlet character of conductor `8`. -/
def chi8 (a : ℕ) : ℤ := tbl8 (a % 8)

/-- `β = B_{1,χ} = k + i t`. -/
def beta (χ : MulChar (ZMod p) GaussianInt) : GaussianInt := ⟨BandParity.k χ, BandParity.t χ⟩

/-- `F₀ = ∑_{0 < n < p/8} χ(n)`. -/
def F0 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 8 * n < p), χ (n : ZMod p)

/-- `∑_{0 ≤ a < 8p} χ(a) χ₈(a) a`. -/
def twistSum8 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ a ∈ range (8 * p), χ (a : ZMod p) * (chi8 a : GaussianInt) * (a : GaussianInt)

/-- `β₃ = B_{1,χχ₈} = (8p)⁻¹ ∑_{a < 8p} χ(a) χ₈(a) a`, coordinatewise with integer division. -/
def beta3 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ⟨(twistSum8 χ).re / (8 * p), (twistSum8 χ).im / (8 * p)⟩

end Defs

/-! ### Statements -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- `λ^j ∣ z ↔ 2^j ∣ N(z)`, so that `v_λ(z) = v₂(N z)`. -/
theorem lambda_pow_dvd_iff (j : ℕ) (z : GaussianInt) : lam ^ j ∣ z ↔ (2 : ℤ) ^ j ∣ z.norm := sorry

/-! #### Part A: the even class -/

/-- **The weight-two identity** (C1): `(7 + 2w) B_{2,χ} = 4 (p Ω - 4 Q₁)`. -/
theorem weight_two_moment_identity {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) :
    (7 + 2 * χ 2) * QuarterSumLadder.B2 χ =
      4 * ((p : GaussianInt) * QuarterSumLadder.Omega χ - 4 * Q1 χ) := sorry

/-- `Q₁ ≡ Q(Q+1)/2 (mod λ)`, so `λ ∣ Q₁ ↔ p ≡ 1 (mod 16)`. -/
theorem quarter_moment_mod_lambda {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) :
    lam ∣ Q1 χ - ((QuarterSumLadder.Q p * (QuarterSumLadder.Q p + 1) / 2 : ℕ) : GaussianInt) ∧
      (lam ∣ Q1 χ ↔ p % 16 = 1) := sorry

/-- **The transfer law** (C1): for `5 ≤ j ≤ 9`, `2^j ∣ N(B_{2,χ}) ↔ 2^(j-4) ∣ N(Ω)`; that is,
`min(v_λ(B_{2,χ}), 9) = min(v_λ(Ω) + 4, 9)`. -/
theorem weight_two_transfer {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) (j : ℕ) (hj5 : 5 ≤ j) (hj9 : j ≤ 9) :
    (2 : ℤ) ^ j ∣ (QuarterSumLadder.B2 χ).norm ↔ (2 : ℤ) ^ (j - 4) ∣ (QuarterSumLadder.Omega χ).norm :=
  sorry

/-- **The fifth bit** (C2): if `16 ∣ N(Ω)` (`32 ∣ h⁻(K)`), then `16 ∣ c₀`, `16 ∣ c₁`, and
`32 ∣ N(Ω)` (`64 ∣ h⁻(K)`) if and only if `c₀ ≡ c₁ (mod 32)`. -/
theorem weight_two_fifth_bit {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1)
    (hχ : orderOf χ = 4) (h16 : (16 : ℤ) ∣ (QuarterSumLadder.Omega χ).norm) :
    (16 : ℤ) ∣ QuarterSumLadder.c0 χ ∧ (16 : ℤ) ∣ QuarterSumLadder.c1 χ ∧
      ((32 : ℤ) ∣ (QuarterSumLadder.Omega χ).norm ↔
        QuarterSumLadder.c0 χ ≡ QuarterSumLadder.c1 χ [ZMOD 32]) := sorry

/-! #### Part B: the odd class -/

/-- **The eighth-interval bridge** (Paper V, Lemma bridge): `β₃ = (1 - i) β + 4i (β + F₀)`, and
`∑_{a<8p} χ(a) χ₈(a) a = 8p β₃`. -/
theorem eighth_interval_bridge {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) :
    beta3 χ = (1 - BandParity.gi) * beta χ + 4 * BandParity.gi * (beta χ + F0 χ) ∧
      twistSum8 χ = 8 * p * beta3 χ := sorry

/-- **The eighth-interval bit** (Paper V, Theorem firstbit (ii) ⟺ (iii)): for `p ≡ 5 (mod 16)`,
`8 ∣ β₃ - (1 - i) β ↔ 2 ∣ β + F₀ ↔` the number of quadratic residues in `(0, p/8)` is odd. -/
theorem eighth_interval_bit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) (hp16 : p % 16 = 5) :
    ((8 : GaussianInt) ∣ beta3 χ - (1 - BandParity.gi) * beta χ ↔ (2 : GaussianInt) ∣ beta χ + F0 χ) ∧
      ((2 : GaussianInt) ∣ beta χ + F0 χ ↔
        Odd ((range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ legendreSym p n = 1)).card) := sorry

/-- **The next bit** (Part D, item D2, elementary core): if `2 ∣ β + F₀`, then
`λ³ ∣ β + F₀ - 2 ↔ Re((1+i)F₀) ≡ Q - κ (mod 4)`. -/
theorem eighth_interval_next_bit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi)
    (h2 : (2 : GaussianInt) ∣ beta χ + F0 χ) :
    lam ^ 3 ∣ beta χ + F0 χ - 2 ↔ (F0 χ).re - (F0 χ).im ≡ BandParity.Q p - BandParity.kappa p [ZMOD 4] :=
  sorry

/-- **The cross-level identity** (Paper V, Theorem crosslevel at level four): `p` divides
`∑_{m<p} (m/p) m²`, and `2k = p⁻¹ ∑_{m<p} (m/p) m² - ∑_{m<p} (m/p) ⌊m²/p⌋`. -/
theorem cross_level_identity {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) :
    (p : ℤ) ∣ ∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2 ∧
      2 * BandParity.k χ = (∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2) / p -
        ∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) := sorry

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
      2 * 2 ^ N * p * u ∧ π ∣ u - 1 := sorry

/-- **The case `N = 3`**: `β₃ = 2u` with `u ≡ 1 (mod 1 + i)`, so `N(β₃/2)` is odd. -/
theorem beta3_half_lambda_unit {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi) :
    ∃ u, beta3 χ = 2 * u ∧ lam ∣ u - 1 := sorry

/-- **`h⁻(K_p)` is odd, in Bernoulli form**: `k` and `t` are odd. -/
theorem beta_coordinates_odd {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
    (hp8 : p % 8 = 5) (hp5 : 5 < p) : Odd (BandParity.k χ) ∧ Odd (BandParity.t χ) := sorry

end QuarticBridge
