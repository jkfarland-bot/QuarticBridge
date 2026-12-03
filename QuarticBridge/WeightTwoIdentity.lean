module

public import QuarticBridge.Sums
public import QuarticBridge.Lambda

@[expose] public section

/-!
# The weight-two identity

For `p ≡ 1 (mod 8)` and a quartic character `χ` with `w = χ(2)`,
`(7 + 2w) B_{2,χ} = 4 (p Ω - 4 Q₁)` with `Q₁ = ∑_{0<n<p/4} χ(n) n` (Part C, item C1).
Also `Q₁ ≡ Q(Q+1)/2 (mod λ)`.
-/

namespace QuarticBridge

open Finset QuarterSumLadder

variable {p : ℕ} [hp : Fact p.Prime]

/-- The first moment of the quarter sum, `Q₁ = ∑_{0 < n < p/4} χ(n) n`. -/
def Q1 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 4 * n < p), χ (n : ZMod p) * (n : GaussianInt)

/-- A sum over `ZMod p` as a sum over `range p`. -/
lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ZMod p → M) :
    ∑ x : ZMod p, F x = ∑ m ∈ range p, F (m : ZMod p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine Finset.sum_nbij' (fun x => x.val) (fun m => (m : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp [ZMod.val_lt]
  · intro m _; simp
  · intro x _; simp
  · intro m hm; simp [ZMod.val_cast_of_lt (mem_range.1 hm)]
  · intro x _; simp

/-- The quarter interval `(0, p/4)` as `1, …, 2s` when `p = 8s + 1`. -/
lemma sum_quarter {M : Type*} [AddCommMonoid M] {s : ℕ} (hs : p = 8 * s + 1) (F : ℕ → M) :
    ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 4 * n < p), F n = ∑ j ∈ range (2 * s), F (j + 1) := by
  have h : (range p).filter (fun n => 0 < n ∧ 4 * n < p) = Ico 1 (2 * s + 1) := by
    ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  exact sum_congr rfl fun j _ => by rw [add_comm]

lemma sum_fourval {z : GaussianInt} (hz : z = 1 ∨ z = gi ∨ z = -1 ∨ z = -gi) :
    ∑ r ∈ range 4, (if z = gi ^ r then gi ^ r else 0) = z := by
  have d := distinct
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [sum_range_succ, gi_sq, gi_cube, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
      d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.1,
      d.2.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2.2.2]

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4)
include hp8 hχ

/-- `Ω = ∑_{0 < n < p/4} χ(n)`. -/
theorem Omega_eq_sum :
    Omega χ = ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 4 * n < p), χ (n : ZMod p) := by
  set S := (range p).filter (fun n => 0 < n ∧ 4 * n < p)
  have hval : ∀ n ∈ S, χ (n : ZMod p) = 1 ∨ χ (n : ZMod p) = gi ∨ χ (n : ZMod p) = -1 ∨
      χ (n : ZMod p) = -gi := by
    intro n hn
    simp only [S, mem_filter, mem_range] at hn
    apply quartic_values χ hχ
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd hn.2.1 h) (by omega)
  have h1 : ∑ n ∈ S, χ (n : ZMod p) =
      ∑ r ∈ range 4, ∑ n ∈ S, (if χ (n : ZMod p) = gi ^ r then gi ^ r else 0) := by
    rw [sum_comm]; exact sum_congr rfl fun n hn => (sum_fourval (hval n hn)).symm
  have h2 : ∀ r, ∑ n ∈ S, (if χ (n : ZMod p) = gi ^ r then gi ^ r else 0) =
      (R χ r : GaussianInt) * gi ^ r := by
    intro r
    rw [← sum_filter, sum_const, nsmul_eq_mul, R, filter_filter]
    simp only [and_assoc]
  rw [h1]; simp only [h2, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
  rw [gi_sq, gi_cube]; ext <;> simp [Omega, gi] <;> ring

end Quartic

/-! ### The identity -/

section Identity

variable {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4)
include hp8 hχ

/-- **The weight-two identity** (C1): `(7 + 2w) B_{2,χ} = 4 (p Ω - 4 Q₁)`. -/
theorem weight_two_identity :
    (7 + 2 * χ 2) * B2 χ = 4 * ((p : GaussianInt) * Omega χ - 4 * Q1 χ) := by
  obtain ⟨s, hs⟩ : ∃ s, p = 8 * s + 1 := ⟨p / 8, by omega⟩
  set f : ℕ → GaussianInt := fun n => χ (n : ZMod p) with hfdef
  set w := χ 2 with hwdef
  have hw2 : w * w = 1 := char_two_sq hp8 hχ
  have hf0 : f 0 = 0 := by simp only [f, Nat.cast_zero]; exact MulChar.map_zero χ
  have hneg : ∀ n, n ≤ p → f (p - n) = f n := by
    intro n hn
    simp only [f]
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, char_neg hp8 hχ]
  have htwo : ∀ n, f (2 * n) = w * f n := by
    intro n; simp [f, w, map_mul]
  have hcast : ∀ n, n ≤ p → ((p - n : ℕ) : GaussianInt) = (p : GaussianInt) - n := by
    intro n hn; rw [Nat.cast_sub hn]
  set T : ℕ → GaussianInt := fun k => ∑ j ∈ range (4 * s), f (j + 1) * ((j + 1 : ℕ) : GaussianInt) ^ k
    with hTdef
  set Om := ∑ j ∈ range (2 * s), f (j + 1) with hOm
  set Qp := ∑ j ∈ range (2 * s), f (j + 1) * ((j + 1 : ℕ) : GaussianInt) with hQp
  have hp' : p = 2 * (4 * s) + 1 := by omega
  -- the full sums
  have hS : ∀ k, ∑ m ∈ range p, f m * (m : GaussianInt) ^ k =
      ∑ x : ZMod p, χ x * ((x.val : ℤ) : GaussianInt) ^ k := by
    intro k
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [sum_zmod_eq_sum_range]
    refine sum_congr rfl fun m hm => ?_
    simp [f, ZMod.val_cast_of_lt (mem_range.1 hm)]
  -- pairing m ↔ p - m
  have hpair : ∀ k, ∑ m ∈ range p, f m * (m : GaussianInt) ^ k =
      ∑ j ∈ range (4 * s), f (j + 1) *
        (((j + 1 : ℕ) : GaussianInt) ^ k + ((p : GaussianInt) - ((j + 1 : ℕ) : GaussianInt)) ^ k) := by
    intro k
    rw [hp', sum_range_pair, ← hp']
    simp only [hf0, zero_mul, zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [hneg _ (by omega), hcast _ (by omega)]
    ring
  -- T₀ = 0
  have hT0 : T 0 = 0 := by
    have hsum0 : ∑ m ∈ range p, f m * (m : GaussianInt) ^ 0 = 0 := by
      simp only [pow_zero, mul_one]
      rw [show ∑ m ∈ range p, f m = ∑ x : ZMod p, χ x by
        rw [sum_zmod_eq_sum_range]]
      apply MulChar.sum_eq_zero_of_ne_one
      intro h1; rw [h1, orderOf_one] at hχ; norm_num at hχ
    rw [hpair 0] at hsum0
    simp only [pow_zero] at hsum0
    have : (2 : GaussianInt) * T 0 = 0 := by
      rw [← hsum0, hTdef]; simp only [pow_zero, mul_one, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 this).resolve_left (by decide)
  -- E1: p B₂ = 2 T₂ - 2 p T₁ + p² T₀
  have hE1 : (p : GaussianInt) * B2 χ = 2 * T 2 - 2 * p * T 1 + (p : GaussianInt) ^ 2 * T 0 := by
    rw [← T2_eq hp8 hχ, T2, show (∑ x : ZMod p, χ x * (((x.val : ℤ) ^ 2 : ℤ) : GaussianInt)) =
      ∑ x : ZMod p, χ x * ((x.val : ℤ) : GaussianInt) ^ 2 by push_cast; rfl, ← hS 2, hpair 2]
    simp only [hTdef, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  -- E2: parity split, p B₂ = w (8 T₂ - 4 p T₁ + p² T₀)
  have hE2 : (p : GaussianInt) * B2 χ = w * (8 * T 2 - 4 * p * T 1 + (p : GaussianInt) ^ 2 * T 0) := by
    rw [← T2_eq hp8 hχ, T2, show (∑ x : ZMod p, χ x * (((x.val : ℤ) ^ 2 : ℤ) : GaussianInt)) =
      ∑ x : ZMod p, χ x * ((x.val : ℤ) : GaussianInt) ^ 2 by push_cast; rfl, ← hS 2, hp',
      sum_range_parity, ← hp']
    simp only [hf0, zero_mul, zero_add, hTdef, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [hneg _ (by omega), hcast _ (by omega), htwo]
    push_cast
    ring
  -- E3: (1 + 2w) T₁ = w (4 Q₁ - p Ω)
  have hE3 : T 1 = 2 * w * Qp + w * ((p : GaussianInt) * (T 0 - Om) - 2 * (T 1 - Qp)) := by
    have hsplit : T 1 = ∑ j ∈ range (2 * s), f (2 * (j + 1)) * ((2 * (j + 1) : ℕ) : GaussianInt) +
        ∑ j ∈ range (2 * s), f (2 * j + 1) * ((2 * j + 1 : ℕ) : GaussianInt) := by
      simp only [hTdef, pow_one]
      rw [show 4 * s = 2 * (2 * s) by ring]
      exact sum_range_succ_parity (2 * s) (fun m => f m * (m : GaussianInt))
    have hevens : ∑ j ∈ range (2 * s), f (2 * (j + 1)) * ((2 * (j + 1) : ℕ) : GaussianInt) =
        2 * w * Qp := by
      rw [hQp, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [htwo]; push_cast; ring
    have hodds : ∑ j ∈ range (2 * s), f (2 * j + 1) * ((2 * j + 1 : ℕ) : GaussianInt) =
        w * ∑ j ∈ range (2 * s), f (2 * s + j + 1) *
          ((p : GaussianInt) - 2 * ((2 * s + j + 1 : ℕ) : GaussianInt)) := by
      rw [mul_sum, ← sum_range_reflect (fun j => f (2 * j + 1) * ((2 * j + 1 : ℕ) : GaussianInt))]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have h1 : 2 * (2 * s - 1 - j) + 1 = p - 2 * (2 * s + j + 1) := by omega
      rw [h1, hneg _ (by omega), htwo, hcast _ (by omega)]
      push_cast; ring
    have hhalf : ∀ k, T k = ∑ j ∈ range (2 * s), f (j + 1) * ((j + 1 : ℕ) : GaussianInt) ^ k +
        ∑ j ∈ range (2 * s), f (2 * s + j + 1) * ((2 * s + j + 1 : ℕ) : GaussianInt) ^ k := by
      intro k
      simp only [hTdef]
      rw [show 4 * s = 2 * s + 2 * s by ring, sum_range_add]
    have hupper : ∑ j ∈ range (2 * s), f (2 * s + j + 1) *
        ((p : GaussianInt) - 2 * ((2 * s + j + 1 : ℕ) : GaussianInt)) =
        (p : GaussianInt) * (T 0 - Om) - 2 * (T 1 - Qp) := by
      rw [hhalf 0, hhalf 1, hOm, hQp]
      simp only [pow_zero, mul_one, pow_one, add_sub_cancel_left, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    conv_lhs => rw [hsplit]
    rw [hevens, hodds, hupper]
  -- assemble
  have hOmega : Omega χ = Om := by
    rw [Omega_eq_sum hp8 hχ, sum_quarter hs]
  have hQ1 : Q1 χ = Qp := by
    rw [Q1, sum_quarter hs]
  have hpne : (p : GaussianInt) ≠ 0 := by
    intro h
    have : ((p : GaussianInt)).re = 0 := by rw [h]; rfl
    simp at this; exact hp.out.ne_zero this
  have hA : (1 - 4 * w) * B2 χ = 4 * w * T 1 := by
    have : (p : GaussianInt) * ((1 - 4 * w) * B2 χ - 4 * w * T 1) = 0 := by
      rw [hT0] at hE1 hE2
      linear_combination hE2 - 4 * w * hE1
    have := (mul_eq_zero.1 this).resolve_left hpne
    linear_combination this
  rw [hOmega, hQ1]
  rw [hT0] at hE3
  linear_combination (-(1 + 2 * w)) * hA - 4 * w * hE3 - (8 * B2 χ + 16 * Qp - 4 * p * Om) * hw2

end Identity

end QuarticBridge
