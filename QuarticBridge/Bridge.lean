module

public import BandParity
public import QuarticBridge.WeightTwoIdentity

@[expose] public section

/-!
# The eighth-interval bridge

For `p ≡ 5 (mod 8)` and the quartic `χ` with `χ(2) = i`, `β = B_{1,χ} = k + i t`,
`F₀ = ∑_{0<n<p/8} χ(n)` and `β₃ = B_{1,χχ₈}` of conductor `8p`:

* `twistSum8_eq`, `bridge`: `β₃ = (1 - i) β + 4i (β + F₀)` (Paper V, Lemma bridge), with exactness
  `∑_{a<8p} χ(a) χ₈(a) a = 8p β₃`;
* `eighth_bit`: for `p ≡ 5 (mod 16)`, `β₃ ≡ (1 - i) β (mod 8) ↔ 2 ∣ β + F₀ ↔` the number of quadratic
  residues in `(0, p/8)` is odd (Paper V, Theorem firstbit (ii) ⟺ (iii));
* `third_bit`: if `2 ∣ β + F₀`, then `λ³ ∣ β + F₀ - 2 ↔ Re((1+i)F₀) ≡ Q - κ (mod 4)` (Part D, D2).

The proof of the bridge is elementary: reindexing `a ↦ ⟨p - 8a⟩_{8p}` turns `F₀` into the sum of
`χ(c) c` over `c ≡ 5 (mod 8)`, and the indicator of that class is a combination of the four characters
modulo `8`, of which the two even twists contribute nothing.
-/

namespace QuarticBridge

open Finset
open BandParity (k t T Q kappa)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Characters modulo 8, as functions of `a % 8` -/

/-- Values of `χ₈`, the even character of conductor `8`, on residues modulo `8`. -/
def tbl8 : ℕ → ℤ
  | 1 => 1 | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0

/-- Values of `χ₋₄` on residues modulo `8`. -/
def tblM4 : ℕ → ℤ
  | 1 => 1 | 5 => 1 | 3 => -1 | 7 => -1 | _ => 0

/-- Values of `χ₋₈` on residues modulo `8`. -/
def tblM8 : ℕ → ℤ
  | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0

/-- The indicator of odd residues modulo `8`. -/
def tblOdd (r : ℕ) : ℤ := (r % 2 : ℕ)

/-- `χ₈(a)`, the even Dirichlet character of conductor `8`. -/
def chi8 (a : ℕ) : ℤ := tbl8 (a % 8)

/-! ### Definitions -/

/-- `β = B_{1,χ} = k + i t`. -/
def beta (χ : MulChar (ZMod p) GaussianInt) : GaussianInt := ⟨k χ, t χ⟩

/-- `F₀ = ∑_{0 < n < p/8} χ(n)`. -/
def F0 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ n ∈ (range p).filter (fun n => 0 < n ∧ 8 * n < p), χ (n : ZMod p)

/-- `∑_{0 ≤ a < 8p} χ(a) χ₈(a) a`. -/
def twistSum8 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ∑ a ∈ range (8 * p), χ (a : ZMod p) * (chi8 a : GaussianInt) * (a : GaussianInt)

/-- `β₃ = B_{1,χχ₈} = (8p)⁻¹ ∑_{a < 8p} χ(a) χ₈(a) a`, coordinatewise with integer division. -/
def beta3 (χ : MulChar (ZMod p) GaussianInt) : GaussianInt :=
  ⟨(twistSum8 χ).re / (8 * p), (twistSum8 χ).im / (8 * p)⟩

/-! ### Generic lemmas -/

lemma tbl_identity (r : ℕ) (hr : r < 8) :
    4 * (if r = 5 then (1 : ℤ) else 0) = tblOdd r + tblM4 r - tblM8 r - tbl8 r := by
  interval_cases r <;> rfl

lemma tblM4_reflect (r : ℕ) (hr : r < 8) : tblM4 ((8 - r) % 8) = -tblM4 r := by
  interval_cases r <;> rfl

lemma tblM8_reflect (r : ℕ) (hr : r < 8) : tblM8 ((8 - r) % 8) = -tblM8 r := by
  interval_cases r <;> rfl

lemma tblM4_sum (r : ℕ) (hr : r < 8) : ∑ j ∈ range 8, tblM4 ((r + 5 * j) % 8) = 0 := by
  interval_cases r <;> decide

lemma tblM8_sum (r : ℕ) (hr : r < 8) : ∑ j ∈ range 8, tblM8 ((r + 5 * j) % 8) = 0 := by
  interval_cases r <;> decide

omit hp in
/-- Block decomposition: `∑_{c < pN} F c = ∑_{j < N} ∑_{b < p} F (pj + b)`. -/
lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ c ∈ range (p * N), F c = ∑ j ∈ range N, ∑ b ∈ range p, F (p * j + b) := by
  induction N with
  | zero => simp
  | succ N ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
include hχ

omit hχ in
lemma chi_add_mul_p (j b : ℕ) : χ ((p * j + b : ℕ) : ZMod p) = χ (b : ZMod p) := by
  push_cast; simp

lemma sum_range_chi : ∑ a ∈ range p, χ (a : ZMod p) = 0 := by
  rw [← sum_zmod_eq_sum_range (fun x => χ x)]
  apply MulChar.sum_eq_zero_of_ne_one
  intro h1; rw [h1, orderOf_one] at hχ; norm_num at hχ

omit hχ in
lemma sum_range_chi_mul : ∑ a ∈ range p, χ (a : ZMod p) * (a : GaussianInt) = T χ := by
  rw [T, sum_zmod_eq_sum_range]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine sum_congr rfl fun a ha => ?_
  rw [ZMod.val_cast_of_lt (mem_range.1 ha)]

/-- `∑_{c < pN} χ(c) c = N T`. -/
lemma sum_range_mul_chi_mul (N : ℕ) :
    ∑ c ∈ range (p * N), χ (c : ZMod p) * (c : GaussianInt) = N * T χ := by
  rw [sum_range_mul_blocks]
  have : ∀ j, ∑ b ∈ range p, χ ((p * j + b : ℕ) : ZMod p) * ((p * j + b : ℕ) : GaussianInt) = T χ := by
    intro j
    simp only [chi_add_mul_p]
    push_cast
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_range_chi hχ, zero_mul, zero_add]
    exact sum_range_chi_mul
  rw [sum_congr rfl (fun j _ => this j)]
  simp

variable (hp8 : p % 8 = 5)
include hp8

lemma mod8_block (j b : ℕ) : (p * j + b) % 8 = (b % 8 + 5 * j) % 8 := by
  have h : p * j % 8 = 5 * j % 8 := Nat.ModEq.mul_right j (show p % 8 = 5 % 8 by omega)
  omega

/-- An even twist of `χ` by a character modulo `8` (given by its table) contributes nothing. -/
lemma even_twist_vanish (tbl : ℕ → ℤ) (hrefl : ∀ r < 8, tbl ((8 - r) % 8) = -tbl r)
    (hsum : ∀ r < 8, ∑ j ∈ range 8, tbl ((r + 5 * j) % 8) = 0) :
    ∑ c ∈ range (8 * p), χ (c : ZMod p) * (tbl (c % 8) : GaussianInt) * (c : GaussianInt) = 0 := by
  set M := 8 * p with hM
  set θ : ℕ → GaussianInt := fun c => χ (c : ZMod p) * (tbl (c % 8) : GaussianInt) with hθ
  have hodd : χ (-1) = -1 := BandParity.quartic_apply_neg_one χ hχ hp8
  -- the total of θ vanishes
  have htot : ∑ c ∈ range M, θ c = 0 := by
    rw [hM, mul_comm, sum_range_mul_blocks, sum_comm]
    refine sum_eq_zero fun b _ => ?_
    simp only [hθ, chi_add_mul_p, ← mul_sum]
    rw [show ∑ j ∈ range 8, (tbl ((p * j + b) % 8) : GaussianInt) =
        ((∑ j ∈ range 8, tbl ((b % 8 + 5 * j) % 8) : ℤ) : GaussianInt) by
      push_cast; exact sum_congr rfl fun j _ => by rw [mod8_block hχ hp8]]
    rw [hsum _ (Nat.mod_lt _ (by norm_num))]; simp
  -- θ is invariant under c ↦ M - c
  have hrefl' : ∀ c, c ≤ M → θ (M - c) = θ c := by
    intro c hc
    simp only [hθ]
    have h1 : ((M - c : ℕ) : ZMod p) = -(c : ZMod p) := by
      rw [Nat.cast_sub hc, hM]; push_cast; simp
    have h2 : (M - c) % 8 = (8 - c % 8) % 8 := by omega
    rw [h1, h2, hrefl _ (Nat.mod_lt _ (by norm_num))]
    rw [show -(c : ZMod p) = -1 * (c : ZMod p) by ring, map_mul, hodd]
    push_cast; ring
  have hM0 : θ M = 0 := by
    simp only [hθ, hM]; push_cast
    rw [show (8 : ZMod p) * p = 0 by simp, MulChar.map_zero, zero_mul]
  set S := ∑ c ∈ range M, θ c * (c : GaussianInt) with hS
  have hS' : S = ∑ c ∈ range (M + 1), θ c * (c : GaussianInt) := by
    rw [sum_range_succ, hM0, zero_mul, add_zero]
  have hreflS : S = ∑ c ∈ range (M + 1), θ c * ((M : GaussianInt) - c) := by
    rw [hS', ← sum_range_reflect]
    refine sum_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    rw [show M + 1 - 1 - c = M - c by omega, hrefl' c (by omega), Nat.cast_sub (by omega)]
  have h2S : 2 * S = 0 := by
    have : S = (M : GaussianInt) * ∑ c ∈ range (M + 1), θ c - S := by
      rw [hS'] at hreflS ⊢
      conv_lhs => rw [hreflS]
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun c _ => by ring
    rw [sum_range_succ, hM0, add_zero, htot, mul_zero, zero_sub] at this
    linear_combination this
  have : S = 0 := (mul_eq_zero.1 h2S).resolve_left (by decide)
  rw [← this, hS]

/-- The odd part: `∑_{c < 8p, c odd} χ(c) c = 8 (1 - χ(2)) T`. -/
lemma odd_part :
    ∑ c ∈ range (8 * p), χ (c : ZMod p) * (tblOdd (c % 8) : GaussianInt) * (c : GaussianInt) =
      8 * (1 - χ 2) * T χ := by
  have hall := sum_range_mul_chi_mul hχ 8
  have hhalf := sum_range_mul_chi_mul hχ 4
  rw [mul_comm p 4] at hhalf
  rw [show p * 8 = 2 * (4 * p) by ring, sum_range_two_mul] at hall
  rw [show 8 * p = 2 * (4 * p) by ring, sum_range_two_mul]
  have he : ∀ j, (tblOdd (2 * j % 8) : GaussianInt) = 0 := by
    intro j; simp only [tblOdd]; rw [show 2 * j % 8 % 2 = 0 by omega]; simp
  have ho : ∀ j, (tblOdd ((2 * j + 1) % 8) : GaussianInt) = 1 := by
    intro j; simp only [tblOdd]; rw [show (2 * j + 1) % 8 % 2 = 1 by omega]; simp
  simp only [he, ho, mul_zero, zero_mul, zero_add, mul_one]
  have hev : ∑ j ∈ range (4 * p), χ ((2 * j : ℕ) : ZMod p) * ((2 * j : ℕ) : GaussianInt) =
      2 * χ 2 * (4 * T χ) := by
    calc ∑ j ∈ range (4 * p), χ ((2 * j : ℕ) : ZMod p) * ((2 * j : ℕ) : GaussianInt)
        = ∑ j ∈ range (4 * p), 2 * χ 2 * (χ (j : ZMod p) * (j : GaussianInt)) := by
          refine sum_congr rfl fun j _ => ?_
          push_cast; rw [map_mul]; ring
      _ = 2 * χ 2 * (4 * T χ) := by rw [← mul_sum, hhalf]; push_cast; ring
  rw [sum_add_distrib, hev] at hall
  push_cast at hall ⊢
  linear_combination hall

variable (hp5 : 5 < p) (hpin : χ 2 = BandParity.gi)
include hp5 hpin

/-- The class `c ≡ 5 (mod 8)`: `∑_{c < 8p, c ≡ 5} χ(c) c = -8 i (T + p F₀)`. -/
lemma class_five :
    ∑ c ∈ range (8 * p), χ (c : ZMod p) * ((if c % 8 = 5 then (1 : ℤ) else 0) : GaussianInt) *
      (c : GaussianInt) = -8 * BandParity.gi * (T χ + p * F0 χ) := by
  have hodd : χ (-1) = -1 := BandParity.quartic_apply_neg_one χ hχ hp8
  have hfilter : ∑ c ∈ range (8 * p), χ (c : ZMod p) *
      ((if c % 8 = 5 then (1 : ℤ) else 0) : GaussianInt) * (c : GaussianInt) =
      ∑ c ∈ (range (8 * p)).filter (fun c => c % 8 = 5), χ (c : ZMod p) * (c : GaussianInt) := by
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  set i : ℕ → ℕ := fun a => if 8 * a < p then p - 8 * a else 9 * p - 8 * a with hi
  have hbij : ∑ c ∈ (range (8 * p)).filter (fun c => c % 8 = 5), χ (c : ZMod p) * (c : GaussianInt) =
      ∑ a ∈ range p, χ ((i a : ℕ) : ZMod p) * ((i a : ℕ) : GaussianInt) := by
    symm
    refine Finset.sum_nbij' i (fun c => if c ≤ p then (p - c) / 8 else (9 * p - c) / 8)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have := mem_range.1 ha
      simp only [mem_filter, mem_range, hi]
      split_ifs <;> omega
    · intro c hc
      simp only [mem_filter, mem_range] at hc
      simp only [mem_range]
      split_ifs <;> omega
    · intro a ha
      have := mem_range.1 ha
      simp only [hi]
      split_ifs <;> omega
    · intro c hc
      simp only [mem_filter, mem_range] at hc
      simp only [hi]
      split_ifs <;> omega
    · intro a _; rfl
  rw [hbij]
  -- χ(i a) = i χ(a)
  have hchi : ∀ a ∈ range p, χ ((i a : ℕ) : ZMod p) = BandParity.gi * χ (a : ZMod p) := by
    intro a ha
    have ha' := mem_range.1 ha
    have hcast : ((i a : ℕ) : ZMod p) = -1 * 2 * 2 * 2 * (a : ZMod p) := by
      simp only [hi]
      split_ifs with h
      · rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
      · rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    rw [hcast, map_mul, map_mul, map_mul, map_mul, hodd, hpin]
    have : BandParity.gi * BandParity.gi = -1 := by
      have := BandParity.gi_sq; rw [sq] at this; exact this
    linear_combination (-(BandParity.gi) * χ (a : ZMod p)) * this
  have hval : ∀ a ∈ range p, ((i a : ℕ) : GaussianInt) =
      (p : GaussianInt) - 8 * a + 8 * p * ((if 8 * a < p then (0 : ℤ) else 1) : GaussianInt) := by
    intro a ha
    have ha' := mem_range.1 ha
    simp only [hi]
    split_ifs with h
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [sum_congr rfl fun a ha => by rw [hchi a ha, hval a ha]]
  -- split into the three sums
  have hF0 : ∑ a ∈ range p, χ (a : ZMod p) * ((if 8 * a < p then (0 : ℤ) else 1) : GaussianInt) =
      -F0 χ := by
    have h1 : ∑ a ∈ range p, χ (a : ZMod p) * ((if 8 * a < p then (0 : ℤ) else 1) : GaussianInt) =
        ∑ a ∈ range p, χ (a : ZMod p) -
          ∑ a ∈ range p, (if 0 < a ∧ 8 * a < p then χ (a : ZMod p) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases h0 : a = 0
      · subst h0; simp [MulChar.map_zero]
      · split_ifs <;> first | omega | simp_all
    rw [h1, sum_range_chi hχ, F0, sum_filter]; ring
  have : ∑ a ∈ range p, BandParity.gi * χ (a : ZMod p) *
      ((p : GaussianInt) - 8 * a + 8 * p * ((if 8 * a < p then (0 : ℤ) else 1) : GaussianInt)) =
      BandParity.gi * ((p : GaussianInt) * ∑ a ∈ range p, χ (a : ZMod p) -
        8 * ∑ a ∈ range p, χ (a : ZMod p) * (a : GaussianInt) +
        8 * p * ∑ a ∈ range p, χ (a : ZMod p) * ((if 8 * a < p then (0 : ℤ) else 1) : GaussianInt)) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this, sum_range_chi hχ, sum_range_chi_mul, hF0]
  ring

/-- **The bridge, sum form**: `∑_{a<8p} χ(a) χ₈(a) a = 8p ((1 - i) β + 4i (β + F₀))`. -/
theorem twistSum8_eq :
    twistSum8 χ = 8 * p * ((1 - BandParity.gi) * beta χ + 4 * BandParity.gi * (beta χ + F0 χ)) := by
  have hT : T χ = (p : GaussianInt) * beta χ := by
    rw [BandParity.T_eq' hχ hp5, beta]; ext <;> simp [BandParity.gi]
  -- 4 ⋅ [c ≡ 5] = odd + χ₋₄ - χ₋₈ - χ₈
  have hcomb : ∑ c ∈ range (8 * p), χ (c : ZMod p) * ((if c % 8 = 5 then (1 : ℤ) else 0) : GaussianInt) *
      (c : GaussianInt) * 4 =
      ∑ c ∈ range (8 * p), χ (c : ZMod p) * (tblOdd (c % 8) : GaussianInt) * (c : GaussianInt) +
      ∑ c ∈ range (8 * p), χ (c : ZMod p) * (tblM4 (c % 8) : GaussianInt) * (c : GaussianInt) -
      ∑ c ∈ range (8 * p), χ (c : ZMod p) * (tblM8 (c % 8) : GaussianInt) * (c : GaussianInt) -
      twistSum8 χ := by
    rw [twistSum8, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    have hc : c % 8 = 5 ↔ c % 8 = 5 := Iff.rfl
    have := tbl_identity (c % 8) (Nat.mod_lt _ (by norm_num))
    simp only [chi8]
    have h' : ((if c % 8 = 5 then (1 : ℤ) else 0) : GaussianInt) * 4 =
        ((tblOdd (c % 8) + tblM4 (c % 8) - tblM8 (c % 8) - tbl8 (c % 8) : ℤ) : GaussianInt) := by
      rw [← this]; push_cast; ring
    push_cast at h' ⊢
    linear_combination (χ (c : ZMod p) * (c : GaussianInt)) * h'
  rw [← sum_mul, class_five hχ hp8 hp5 hpin, odd_part hχ hp8,
    even_twist_vanish hχ hp8 tblM4 tblM4_reflect tblM4_sum,
    even_twist_vanish hχ hp8 tblM8 tblM8_reflect tblM8_sum, hpin, hT] at hcomb
  linear_combination hcomb

/-- **The bridge** (Paper V, Lemma bridge): `β₃ = (1 - i) β + 4i (β + F₀)`, and
`∑_{a<8p} χ(a) χ₈(a) a = 8p β₃`. -/
theorem bridge :
    beta3 χ = (1 - BandParity.gi) * beta χ + 4 * BandParity.gi * (beta χ + F0 χ) ∧
      twistSum8 χ = 8 * p * beta3 χ := by
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - BandParity.gi) * beta χ + 4 * BandParity.gi * (beta χ + F0 χ) :=
    ⟨_, rfl⟩
  rw [← hz]
  have h := twistSum8_eq hχ hp8 hp5 hpin
  rw [← hz] at h
  have hpos : (8 * p : ℤ) ≠ 0 := by have := hp.out.pos; positivity
  have hre : (twistSum8 χ).re = 8 * p * z.re := by rw [h]; simp
  have him : (twistSum8 χ).im = 8 * p * z.im := by rw [h]; simp
  have hb : beta3 χ = z := by
    ext
    · simp only [beta3]; rw [hre, Int.mul_ediv_cancel_left _ hpos]
    · simp only [beta3]; rw [him, Int.mul_ediv_cancel_left _ hpos]
  exact ⟨hb, by rw [hb, h]⟩

end Quartic

end QuarticBridge
