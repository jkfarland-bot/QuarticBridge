module

public import Mathlib

@[expose] public section

/-!
# Index splitting for finite sums over `(0, p)`

Generic lemmas used to pair `m` with `p - m` and to split `(0, p)` by parity, with `p = 2r + 1` odd.
-/

namespace QuarticBridge

open Finset

variable {M : Type*} [AddCommMonoid M]

/-- `∑_{m < 2r + 1} g m = g 0 + ∑_{j < r} (g (2j + 1) + g (2j + 2))`. -/
theorem sum_range_two_mul_add_one (r : ℕ) (g : ℕ → M) :
    ∑ m ∈ range (2 * r + 1), g m = g 0 + ∑ j ∈ range r, (g (2 * j + 1) + g (2 * j + 2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [add_assoc]

/-- `∑_{m < 2r} g m = ∑_{j < r} (g (2j) + g (2j + 1))`. -/
theorem sum_range_two_mul (r : ℕ) (g : ℕ → M) :
    ∑ m ∈ range (2 * r), g m = ∑ j ∈ range r, (g (2 * j) + g (2 * j + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- Reflection on `range r`, in the form used below. -/
theorem sum_range_reflect' (r : ℕ) (g : ℕ → M) :
    ∑ j ∈ range r, g (r - 1 - j) = ∑ j ∈ range r, g j :=
  sum_range_reflect g r

/-- Pairing `m ↔ 2r + 1 - m`:
`∑_{m < 2r + 1} g m = g 0 + ∑_{j < r} (g (j + 1) + g (2r + 1 - (j + 1)))`. -/
theorem sum_range_pair (r : ℕ) (g : ℕ → M) :
    ∑ m ∈ range (2 * r + 1), g m = g 0 + ∑ j ∈ range r, (g (j + 1) + g (2 * r + 1 - (j + 1))) := by
  rw [show 2 * r + 1 = 1 + r + r by ring, sum_range_add, sum_range_add, sum_range_one, add_assoc,
    sum_add_distrib]
  congr 2
  · exact sum_congr rfl fun j _ => by rw [add_comm]
  · rw [← sum_range_reflect' r]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    congr 1
    omega

/-- Parity split of `(0, 2r + 1)`: the even `m = 2(j + 1)` and the odd `m = 2r + 1 - 2(j + 1)`,
`j < r`. -/
theorem sum_range_parity (r : ℕ) (g : ℕ → M) :
    ∑ m ∈ range (2 * r + 1), g m =
      g 0 + ∑ j ∈ range r, (g (2 * (j + 1)) + g (2 * r + 1 - 2 * (j + 1))) := by
  rw [sum_range_two_mul_add_one, sum_add_distrib, sum_add_distrib, add_comm
    (∑ j ∈ range r, g (2 * j + 1))]
  congr 2
  · rw [← sum_range_reflect' r]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    congr 1
    omega

/-- Parity split of `(0, 2r]` with `r = 2t`: the even `m = 2(j + 1)`, `j < t`, and the odd
`m = 2j + 1`, `j < t`, written as `4t + 1 - 2n` for `n = 2t - j`... in the form
`∑_{j < 2t} g (j + 1) = ∑_{j < t} g (2(j + 1)) + ∑_{j < t} g (2j + 1)`. -/
theorem sum_range_succ_parity (t : ℕ) (g : ℕ → M) :
    ∑ j ∈ range (2 * t), g (j + 1) = ∑ j ∈ range t, g (2 * (j + 1)) + ∑ j ∈ range t, g (2 * j + 1) := by
  rw [sum_range_two_mul, sum_add_distrib, add_comm]
  congr 1

end QuarticBridge
