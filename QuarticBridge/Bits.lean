module

public import QuarticBridge.Bridge

@[expose] public section

/-!
# The first and second bits of `β + F₀`

For `p ≡ 5 (mod 8)` and the quartic `χ` with `χ(2) = i`:

* `eighth_bit` (Paper V, Theorem firstbit (ii) ⟺ (iii)): for `p ≡ 5 (mod 16)`,
  `8 ∣ β₃ - (1 - i) β ↔ 2 ∣ β + F₀ ↔` the number of quadratic residues in `(0, p/8)` is odd;
* `third_bit` (Part D, item D2, elementary core): if `2 ∣ β + F₀`, then
  `λ³ ∣ β + F₀ - 2 ↔ Re((1+i)F₀) ≡ Q - κ (mod 4)`.
-/

namespace QuarticBridge

open Finset
open BandParity (k t T Q kappa)

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_dvd_iff (z : GaussianInt) : (2 : GaussianInt) ∣ z ↔ (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
  rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) by norm_num, Zsqrtd.intCast_dvd]

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (hp8 : p % 8 = 5) (hp5 : 5 < p)
  (hpin : χ 2 = BandParity.gi)
include hχ hp8 hp5 hpin

/-- `8 ∣ β₃ - (1 - i) β ↔ 2 ∣ β + F₀`. -/
lemma eighth_bit_first :
    (8 : GaussianInt) ∣ beta3 χ - (1 - BandParity.gi) * beta χ ↔ (2 : GaussianInt) ∣ beta χ + F0 χ := by
  rw [(bridge hχ hp8 hp5 hpin).1]
  set z := beta χ + F0 χ
  have hgi : BandParity.gi * BandParity.gi = -1 := by
    have := BandParity.gi_sq; rw [sq] at this; exact this
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨-BandParity.gi * w, ?_⟩
    have h4 : (4 : GaussianInt) * (z - 2 * (-BandParity.gi * w)) = 0 := by
      linear_combination (-BandParity.gi) * hw + 4 * z * hgi
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by decide))
  · rintro ⟨w, hw⟩
    exact ⟨BandParity.gi * w, by rw [hw]; ring⟩

/-- **The eighth-interval bit** (Paper V, Theorem firstbit (ii) ⟺ (iii)). For `p ≡ 5 (mod 16)`:
`8 ∣ β₃ - (1 - i) β ↔ 2 ∣ β + F₀`, and `2 ∣ β + F₀ ↔` the number of quadratic residues in
`(0, p/8)` is odd. -/
theorem eighth_bit (hp16 : p % 16 = 5) :
    ((8 : GaussianInt) ∣ beta3 χ - (1 - BandParity.gi) * beta χ ↔ (2 : GaussianInt) ∣ beta χ + F0 χ) ∧
      ((2 : GaussianInt) ∣ beta χ + F0 χ ↔
        Odd ((range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ IsSquare (n : ZMod p))).card) := by
  refine ⟨eighth_bit_first hχ hp8 hp5 hpin, ?_⟩
  set S := (range p).filter (fun n => 0 < n ∧ 8 * n < p) with hS
  set q := ((range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ IsSquare (n : ZMod p))).card with hq
  -- the interval has an even number of elements
  have hcardS : S.card = 2 * (p / 16) := by
    have : S = Ico 1 (2 * (p / 16) + 1) := by
      ext n; simp only [hS, mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega
  -- residues: q = #{n ∈ S : IsSquare n}
  have hqS : q = (S.filter (fun n : ℕ => IsSquare ((n : ℕ) : ZMod p))).card := by
    rw [hq, hS, filter_filter]; simp only [and_assoc]
  have hqle : q ≤ S.card := by rw [hqS]; exact card_filter_le _ _
  -- F₀ ≡ q + i (|S| - q) mod 2
  have hneg : (S.filter (fun n : ℕ => ¬ IsSquare ((n : ℕ) : ZMod p))).card = S.card - q := by
    have := card_filter_add_card_filter_not (s := S) (fun n : ℕ => IsSquare ((n : ℕ) : ZMod p))
    rw [← hqS] at this; omega
  have hsum : ∑ n ∈ S, (if IsSquare (n : ZMod p) then (1 : GaussianInt) else BandParity.gi) =
      (q : GaussianInt) + BandParity.gi * ((S.card - q : ℕ) : GaussianInt) := by
    rw [sum_ite, sum_const, sum_const, ← hqS, hneg, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  have hmod : (2 : GaussianInt) ∣
      F0 χ - ((q : GaussianInt) + BandParity.gi * ((S.card - q : ℕ) : GaussianInt)) := by
    rw [← hsum, F0, ← hS, ← sum_sub_distrib]
    refine dvd_sum fun n hn => ?_
    simp only [hS, mem_filter, mem_range] at hn
    have hn0 : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; exact absurd (Nat.le_of_dvd hn.2.1 h) (by omega)
    have hsq := BandParity.isSquare_iff_char hχ hn0
    have d := BandParity.distinct
    rcases BandParity.quartic_values χ hχ hn0 with h | h | h | h <;> rw [h] at hsq ⊢
    · rw [ite_eq_left_iff.2 ?_]; rotate_left; exact fun h => absurd (hsq.2 (Or.inl rfl)) h; simp
    · rw [ite_eq_right (by rw [hsq]; simp [d.2.2.2.2.1, BandParity.gi_ne_one])]; simp
    · rw [ite_eq_left (hsq.2 (Or.inr rfl))]; exact ⟨-1, by ring⟩
    · rw [ite_eq_right (by rw [hsq]; simp [d.2.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2.2.2])]
      exact ⟨-BandParity.gi, by ring⟩
  set w := beta χ + ((q : GaussianInt) + BandParity.gi * ((S.card - q : ℕ) : GaussianInt)) with hw
  have hzw : (2 : GaussianInt) ∣ beta χ + F0 χ ↔ (2 : GaussianInt) ∣ w := by
    have h' : beta χ + F0 χ = w + (F0 χ - ((q : GaussianInt) +
        BandParity.gi * ((S.card - q : ℕ) : GaussianInt))) := by rw [hw]; ring
    rw [h']
    exact (dvd_add_left hmod)
  rw [hzw, two_dvd_iff]
  have hre : w.re = k χ + q := by rw [hw]; simp [beta, BandParity.gi]
  have him : w.im = t χ + ((S.card : ℤ) - q) := by
    rw [hw]; simp [beta, BandParity.gi, Nat.cast_sub hqle]
  rw [hre, him, hcardS]
  obtain ⟨a, ha⟩ := BandParity.odd_k' hχ hp8 hp5
  obtain ⟨b, hb⟩ := BandParity.odd_t' hχ hp8 hp5
  rw [ha, hb, Nat.odd_iff]
  push_cast
  constructor
  · rintro ⟨h1, _⟩; omega
  · intro h; constructor <;> omega

/-- `eighth_bit` with the quadratic residues counted by the Legendre symbol. -/
theorem eighth_bit_legendre (hp16 : p % 16 = 5) :
    ((8 : GaussianInt) ∣ beta3 χ - (1 - BandParity.gi) * beta χ ↔ (2 : GaussianInt) ∣ beta χ + F0 χ) ∧
      ((2 : GaussianInt) ∣ beta χ + F0 χ ↔
        Odd ((range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ legendreSym p n = 1)).card) := by
  have hfil : (range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ legendreSym p n = 1) =
      (range p).filter (fun n => 0 < n ∧ 8 * n < p ∧ IsSquare (n : ZMod p)) := by
    refine filter_congr fun n hn => ?_
    simp only [mem_range] at hn
    constructor
    · rintro ⟨h0, h8, hl⟩
      refine ⟨h0, h8, ?_⟩
      have hn0 : ((n : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        intro h; exact absurd (Nat.le_of_dvd h0 h) (by omega)
      have := (legendreSym.eq_one_iff p hn0).1 hl
      rwa [Int.cast_natCast] at this
    · rintro ⟨h0, h8, hs⟩
      refine ⟨h0, h8, ?_⟩
      have hn0 : ((n : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        intro h; exact absurd (Nat.le_of_dvd h0 h) (by omega)
      exact (legendreSym.eq_one_iff p hn0).2 (by rwa [Int.cast_natCast])
  rw [hfil]
  exact eighth_bit hχ hp8 hp5 hpin hp16

/-- **The second bit** (Part D, item D2, elementary core): if `2 ∣ β + F₀`, then
`λ³ ∣ β + F₀ - 2 ↔ Re((1+i)F₀) ≡ Q - κ (mod 4)`. -/
theorem third_bit (h2 : (2 : GaussianInt) ∣ beta χ + F0 χ) :
    lam ^ 3 ∣ beta χ + F0 χ - 2 ↔ (F0 χ).re - (F0 χ).im ≡ Q p - kappa p [ZMOD 4] := by
  obtain ⟨w, hw⟩ := h2
  have hre : 2 * w.re = k χ + (F0 χ).re := by
    have := congrArg Zsqrtd.re hw; simp [beta] at this; linarith
  have him : 2 * w.im = t χ + (F0 χ).im := by
    have := congrArg Zsqrtd.im hw; simp [beta] at this; linarith
  rw [hw, lam_pow_dvd_iff]
  have hN : (2 * w - 2 : GaussianInt).norm = 4 * ((w.re - 1) ^ 2 + w.im ^ 2) := by
    rw [norm_eq']; simp; ring
  rw [hN]
  have hcc := BandParity.coordinate_congruence' hχ hp8 hp5 hpin
  have hA := QuarterSumLadder.sq_mod_two (w.re - 1)
  have hB := QuarterSumLadder.sq_mod_two w.im
  obtain ⟨a, ha⟩ := BandParity.odd_k' hχ hp8 hp5
  obtain ⟨b, hb⟩ := BandParity.odd_t' hχ hp8 hp5
  unfold Int.ModEq at hcc ⊢
  generalize (w.re - 1) ^ 2 = A at hA ⊢
  generalize w.im ^ 2 = B at hB ⊢
  constructor <;> intro h <;> omega

end Quartic

end QuarticBridge
