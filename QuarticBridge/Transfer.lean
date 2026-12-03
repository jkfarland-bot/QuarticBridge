module

public import QuarticBridge.WeightTwoIdentity

@[expose] public section

/-!
# The transfer law and the fifth bit

For `p ≡ 1 (mod 8)` and a quartic `χ`:

* `Q1_mod_lam`, `lam_dvd_Q1_iff`: `Q₁ ≡ Q(Q+1)/2 (mod λ)`, so `λ ∣ Q₁ ↔ p ≡ 1 (mod 16)`;
* `transfer`: for `5 ≤ j ≤ 9`, `2^j ∣ N(B_{2,χ}) ↔ 2^(j-4) ∣ N(Ω)`, that is
  `min(v_λ(B_{2,χ}), 9) = min(v_λ(Ω) + 4, 9)`;
* `fifth_bit`: if `16 ∣ N(Ω)` then `16 ∣ c₀`, `16 ∣ c₁`, and `32 ∣ N(Ω) ↔ c₀ ≡ c₁ (mod 32)`.

With `h⁻(K) = 2 N(Ω)` (not formalized), `16 ∣ N(Ω)` is `32 ∣ h⁻(K)` and `32 ∣ N(Ω)` is `64 ∣ h⁻(K)`.
-/

namespace QuarticBridge

open Finset QuarterSumLadder

variable {p : ℕ} [hp : Fact p.Prime]

lemma lam_dvd_fourval_sub_one {z : GaussianInt} (hz : z = 1 ∨ z = gi ∨ z = -1 ∨ z = -gi) :
    lam ∣ z - 1 := by
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · exact ⟨gi, by ext <;> simp [lam, gi]⟩
  · exact ⟨gi - 1, by ext <;> simp [lam, gi]⟩
  · exact ⟨-1, by ext <;> simp [lam, gi]⟩

lemma sum_range_succ_id (n : ℕ) : (∑ j ∈ range n, (j + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_mul, ih]; ring

/-- `λ^k ∣ p Ω ↔ λ^k ∣ Ω`, since `N(p) = p²` is odd. -/

lemma lam_pow_dvd_p_mul_iff (hp8 : p % 8 = 1) (k : ℕ) (z : GaussianInt) :
    lam ^ k ∣ (p : GaussianInt) * z ↔ lam ^ k ∣ z := by
  rw [lam_pow_dvd_iff, lam_pow_dvd_iff]
  apply two_pow_dvd_norm_mul_iff
  rw [show (p : GaussianInt) = ((p : ℤ) : GaussianInt) by push_cast; rfl, norm_eq']
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  have hodd : Odd (p : ℤ) := by
    have : p % 2 = 1 := by omega
    exact Int.odd_iff.2 (by exact_mod_cast this)
  simpa using hodd.pow

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4)
include hp8 hχ

/-- `Q₁ ≡ Q(Q+1)/2 (mod λ)`. -/
theorem Q1_mod_lam : lam ∣ Q1 χ - ((Q p * (Q p + 1) / 2 : ℕ) : GaussianInt) := by
  obtain ⟨s, hs⟩ : ∃ s, p = 8 * s + 1 := ⟨p / 8, by omega⟩
  have hQ : Q p = 2 * s := by unfold Q; omega
  have hN : Q p * (Q p + 1) / 2 = ∑ j ∈ range (2 * s), (j + 1) := by
    rw [hQ]; refine Nat.div_eq_of_eq_mul_left (by norm_num) ?_
    rw [sum_range_succ_id]
  rw [hN, Q1, sum_quarter hs]
  push_cast
  rw [← sum_sub_distrib]
  refine dvd_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  have hval : χ ((j + 1 : ℕ) : ZMod p) = 1 ∨ χ ((j + 1 : ℕ) : ZMod p) = gi ∨
      χ ((j + 1 : ℕ) : ZMod p) = -1 ∨ χ ((j + 1 : ℕ) : ZMod p) = -gi := by
    apply quartic_values χ hχ
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨c, hc⟩ := lam_dvd_fourval_sub_one hval
  refine ⟨c * ((j + 1 : ℕ) : GaussianInt), ?_⟩
  have : χ ((j + 1 : ℕ) : ZMod p) * ((j + 1 : ℕ) : GaussianInt) - ((j + 1 : ℕ) : GaussianInt) =
      (χ ((j + 1 : ℕ) : ZMod p) - 1) * ((j + 1 : ℕ) : GaussianInt) := by ring
  push_cast at this hc ⊢
  rw [this, hc]; ring

/-- `λ ∣ Q₁ ↔ p ≡ 1 (mod 16)`. -/
theorem lam_dvd_Q1_iff : lam ∣ Q1 χ ↔ p % 16 = 1 := by
  have h := Q1_mod_lam hp8 hχ
  have hQ : Q p * (Q p + 1) / 2 = (p / 8) * (2 * (p / 8) + 1) := by
    unfold Q
    have : (p - 1) / 4 = 2 * (p / 8) := by omega
    rw [this]
    rw [show 2 * (p / 8) * (2 * (p / 8) + 1) = (p / 8) * (2 * (p / 8) + 1) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  rw [hQ] at h
  have key : lam ∣ (((p / 8) * (2 * (p / 8) + 1) : ℕ) : GaussianInt) ↔ p % 16 = 1 := by
    rw [show ((((p / 8) * (2 * (p / 8) + 1) : ℕ) : GaussianInt)) =
      ((((p / 8) * (2 * (p / 8) + 1) : ℕ) : ℤ) : GaussianInt) by push_cast; rfl, lam_dvd_intCast]
    push_cast
    constructor
    · intro h2
      have : (2 : ℤ) ∣ ((p / 8 : ℕ) : ℤ) := by
        rcases (Int.prime_two.dvd_mul).1 h2 with h | h
        · exact h
        · exfalso; omega
      omega
    · intro h16
      have : (2 : ℤ) ∣ ((p / 8 : ℕ) : ℤ) := by omega
      exact dvd_mul_of_dvd_left this _
  constructor
  · intro hq
    apply key.1
    have := dvd_sub hq h
    simpa using this
  · intro h16
    have := dvd_add h (key.2 h16)
    simpa using this

/-- `λ^k ∣ p Ω - 4 Q₁ ↔ λ^k ∣ Ω` for `k ≤ 5`. -/
lemma lam_pow_dvd_combo_iff (k : ℕ) (hk : k ≤ 5) :
    lam ^ k ∣ (p : GaussianInt) * Omega χ - 4 * Q1 χ ↔ lam ^ k ∣ Omega χ := by
  rw [← lam_pow_dvd_p_mul_iff hp8 k (Omega χ)]
  have h4 : lam ^ 4 ∣ 4 * Q1 χ := lam_pow_four_dvd_four_mul _
  by_cases hk4 : k ≤ 4 ∨ p % 16 = 1
  · have hQ : lam ^ k ∣ 4 * Q1 χ := by
      rcases hk4 with hk4 | h16
      · exact dvd_trans (pow_dvd_pow lam hk4) h4
      · obtain ⟨c, hc⟩ := (lam_dvd_Q1_iff hp8 hχ).2 h16
        refine dvd_trans (pow_dvd_pow lam hk) ⟨-c, ?_⟩
        rw [hc, pow_succ, lam_pow_four]; ring
    constructor
    · intro h; simpa using dvd_add h hQ
    · intro h; exact dvd_sub h hQ
  · push Not at hk4
    have hk5 : k = 5 := by omega
    have h9 : p % 16 = 9 := by omega
    subst hk5
    have hnot3 : ¬ lam ^ 3 ∣ Omega χ := by
      rw [lam_pow_dvd_iff]
      have ht := first_thresholds hp8 hχ
      rcases char_two hp8 hχ with hw | hw
      · intro h8; exact (ht.2.1 hw h9).2 (by norm_num at h8 ⊢; exact h8)
      · intro h8; exact (ht.1 hw).2 (dvd_trans (by norm_num) h8)
    have hnot : ¬ lam ^ 5 ∣ (p : GaussianInt) * Omega χ := by
      rw [lam_pow_dvd_p_mul_iff hp8]
      intro h; exact hnot3 (dvd_trans (pow_dvd_pow lam (by norm_num)) h)
    constructor
    · intro h
      exfalso
      have h4' : lam ^ 4 ∣ (p : GaussianInt) * Omega χ := by
        have := dvd_add (dvd_trans (pow_dvd_pow lam (by norm_num)) h) h4
        simpa using this
      rw [lam_pow_dvd_p_mul_iff hp8] at h4'
      exact hnot3 (dvd_trans (pow_dvd_pow lam (by norm_num)) h4')
    · intro h; exact absurd h hnot

/-- **The transfer law** (C1): for `5 ≤ j ≤ 9`, `2^j ∣ N(B_{2,χ}) ↔ 2^(j-4) ∣ N(Ω)`. -/
theorem transfer (j : ℕ) (hj5 : 5 ≤ j) (hj9 : j ≤ 9) :
    (2 : ℤ) ^ j ∣ (B2 χ).norm ↔ (2 : ℤ) ^ (j - 4) ∣ (Omega χ).norm := by
  have hu : Odd (7 + 2 * χ 2 : GaussianInt).norm := by
    rcases char_two hp8 hχ with hw | hw <;> rw [hw, norm_eq'] <;> decide
  rw [← two_pow_dvd_norm_mul_iff hu, weight_two_identity hp8 hχ, Zsqrtd.norm_mul,
    ← lam_pow_dvd_iff (j - 4), ← lam_pow_dvd_combo_iff hp8 hχ (j - 4) (by omega), lam_pow_dvd_iff]
  have h4 : (4 : GaussianInt).norm = 2 ^ 4 := by rw [norm_eq']; decide
  rw [h4, show j = 4 + (j - 4) by omega, pow_add]
  rw [show 4 + (j - 4) - 4 = j - 4 by omega]
  exact mul_dvd_mul_iff_left (by norm_num)

/-- **The fifth bit** (C2): if `16 ∣ N(Ω)` then `16 ∣ c₀`, `16 ∣ c₁`, and
`32 ∣ N(Ω) ↔ c₀ ≡ c₁ (mod 32)`. -/
theorem fifth_bit (h16 : (16 : ℤ) ∣ (Omega χ).norm) :
    (16 : ℤ) ∣ c0 χ ∧ (16 : ℤ) ∣ c1 χ ∧ ((32 : ℤ) ∣ (Omega χ).norm ↔ c0 χ ≡ c1 χ [ZMOD 32]) := by
  have h8 : (2 : ℤ) ^ 8 ∣ (B2 χ).norm := (transfer hp8 hχ 8 (by norm_num) (by norm_num)).2
    (by norm_num; exact h16)
  obtain ⟨d, hd⟩ := (lam_pow_dvd_iff 8 (B2 χ)).2 h8
  have hl8 : lam ^ 8 = 16 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, lam_pow_four]; norm_num
  rw [hl8] at hd
  have hc0 : c0 χ = 16 * d.re := by
    have := congrArg Zsqrtd.re hd; simpa [B2] using this
  have hc1 : c1 χ = 16 * d.im := by
    have := congrArg Zsqrtd.im hd; simpa [B2] using this
  refine ⟨⟨d.re, hc0⟩, ⟨d.im, hc1⟩, ?_⟩
  have h9 := transfer hp8 hχ 9 (by norm_num) (by norm_num)
  norm_num at h9
  rw [← h9, hd, Zsqrtd.norm_mul, norm_eq', norm_eq' d, Int.ModEq, hc0, hc1]
  simp only [show (16 : GaussianInt).re = 16 by rfl, show (16 : GaussianInt).im = 0 by rfl]
  have ha := QuarterSumLadder.sq_mod_two d.re
  have hb := QuarterSumLadder.sq_mod_two d.im
  constructor <;> intro h <;> omega

end Quartic

end QuarticBridge
