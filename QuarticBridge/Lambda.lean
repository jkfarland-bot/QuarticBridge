module

public import QuarterSumLadder

@[expose] public section

/-!
# Divisibility by powers of `λ = 1 + i` in `ℤ[i]`

`λ^j ∣ z` if and only if `2^j ∣ N(z)`, so that `v_λ(z) = v₂(N z)`; multiplying by an element of
odd norm does not change divisibility of the norm by powers of `2`; and `λ ∣ m` for an integer `m`
exactly when `m` is even.
-/

namespace QuarticBridge

open QuarterSumLadder

/-- `λ = 1 + i`. -/
def lam : GaussianInt := 1 + gi

lemma norm_eq' (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma norm_pow' (z : GaussianInt) (j : ℕ) : (z ^ j).norm = z.norm ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

lemma norm_lam : lam.norm = 2 := by
  rw [norm_eq']; simp [lam, gi]

lemma norm_lam_pow (j : ℕ) : (lam ^ j).norm = 2 ^ j := by
  rw [norm_pow', norm_lam]

/-- `λ ∣ z ↔ 2 ∣ N(z)`. -/
theorem lam_dvd_iff (z : GaussianInt) : lam ∣ z ↔ (2 : ℤ) ∣ z.norm := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Zsqrtd.norm_mul, norm_lam]; exact dvd_mul_right _ _
  · intro h
    rw [norm_eq'] at h
    have hsum : (2 : ℤ) ∣ z.re + z.im := by
      rcases Int.emod_two_eq_zero_or_one z.re with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one z.im with h2 | h2
      · omega
      · exfalso
        have := QuarterSumLadder.sq_mod_two z.re
        have := QuarterSumLadder.sq_mod_two z.im
        omega
      · exfalso
        have := QuarterSumLadder.sq_mod_two z.re
        have := QuarterSumLadder.sq_mod_two z.im
        omega
      · omega
    obtain ⟨a, ha⟩ := hsum
    refine ⟨⟨a, a - z.re⟩, ?_⟩
    ext <;> simp [lam, gi]; linarith

/-- `λ^j ∣ z ↔ 2^j ∣ N(z)`. -/
theorem lam_pow_dvd_iff (j : ℕ) (z : GaussianInt) : lam ^ j ∣ z ↔ (2 : ℤ) ^ j ∣ z.norm := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    constructor
    · rintro ⟨c, rfl⟩
      rw [Zsqrtd.norm_mul, norm_lam_pow]; exact dvd_mul_right _ _
    · intro h
      have h2 : (2 : ℤ) ∣ z.norm := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero j)) h
      obtain ⟨c, rfl⟩ := (lam_dvd_iff z).2 h2
      rw [Zsqrtd.norm_mul, norm_lam, pow_succ, mul_comm ((2 : ℤ) ^ j)] at h
      have hc : (2 : ℤ) ^ j ∣ c.norm := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h
      obtain ⟨d, rfl⟩ := (ih c).2 hc
      exact ⟨d, by ring⟩

/-- Multiplying by an element of odd norm does not change divisibility of the norm by `2^j`. -/
theorem two_pow_dvd_norm_mul_iff {u : GaussianInt} (hu : Odd u.norm) (j : ℕ) (z : GaussianInt) :
    (2 : ℤ) ^ j ∣ (u * z).norm ↔ (2 : ℤ) ^ j ∣ z.norm := by
  rw [Zsqrtd.norm_mul]
  constructor
  · intro h
    have hcop : IsCoprime ((2 : ℤ) ^ j) u.norm := by
      exact IsCoprime.pow_left (Int.isCoprime_two_left.2 hu)
    exact hcop.dvd_of_dvd_mul_left h
  · intro h; exact dvd_mul_of_dvd_right h _

/-- For an integer `m`, `λ ∣ m ↔ 2 ∣ m`. -/
theorem lam_dvd_intCast (m : ℤ) : lam ∣ (m : GaussianInt) ↔ (2 : ℤ) ∣ m := by
  rw [lam_dvd_iff, norm_eq']
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  constructor
  · intro h
    have := QuarterSumLadder.sq_mod_two m
    omega
  · rintro ⟨k, rfl⟩; exact ⟨2 * k ^ 2, by ring⟩

/-- `λ⁴ = -4`. -/
lemma lam_pow_four : lam ^ 4 = -4 := by
  ext <;> simp [lam, gi, pow_succ]

/-- `4 = -λ⁴`, so `λ⁴ ∣ 4 z`. -/
lemma lam_pow_four_dvd_four_mul (z : GaussianInt) : lam ^ 4 ∣ 4 * z :=
  ⟨-z, by rw [lam_pow_four]; ring⟩

end QuarticBridge
