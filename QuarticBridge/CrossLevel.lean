module

public import QuarticBridge.Bridge

@[expose] public section

/-!
# The cross-level identity at level four

For `p ≡ 5 (mod 8)` and a quartic `χ` with `B_{1,χ} = k + i t`,
`2k = B_{2,(·/p)} - ∑_{m<p} (m/p) ⌊m²/p⌋`, where `B_{2,(·/p)} = p⁻¹ ∑_{m<p} (m/p) m²` is an integer
(Paper V, Theorem crosslevel at `a = 2`). The proof substitutes `n = ⟨m²⟩` in the trace
`B_{1,χ} + B_{1,χ̄} = 2k`.
-/

namespace QuarticBridge

open Finset
open BandParity (k t T Q kappa)

variable {p : ℕ} [hp : Fact p.Prime]

section Quartic

variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (hp8 : p % 8 = 5) (hp5 : 5 < p)
include hχ hp8 hp5

/-- `(x/p) = χ(x)²` in `ℤ[i]`. -/
lemma quadraticChar_eq_char_sq (x : ZMod p) :
    ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = χ x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero]
  · rcases BandParity.quartic_values χ hχ hx with h | h | h | h
    · rw [BandParity.quadraticChar_of_char_one hχ hx (Or.inl h), h]; simp
    · rw [BandParity.quadraticChar_of_char_gi hχ hx (Or.inl h), h, BandParity.gi_sq]; simp
    · rw [BandParity.quadraticChar_of_char_one hχ hx (Or.inr h), h]; simp
    · rw [BandParity.quadraticChar_of_char_gi hχ hx (Or.inr h), h, neg_sq, BandParity.gi_sq]; simp

/-- `(x/p) χ(x) = χ̄(x)`. -/
lemma quadraticChar_mul_char (x : ZMod p) :
    ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) * χ x = star (χ x) := by
  rw [quadraticChar_eq_char_sq hχ hp8 hp5, ← BandParity.pow_three_apply hχ, MulChar.pow_apply' χ
    (by norm_num)]
  ring

/-- `∑_{m<p} (m/p) ⟨m²⟩ = 2 p k`. -/
lemma sum_legendre_mod :
    ∑ m ∈ range p, (legendreSym p m : GaussianInt) * ((m ^ 2 % p : ℕ) : GaussianInt) =
      2 * p * k χ := by
  have hp2 : p ≠ 2 := by omega
  -- to a sum over `ZMod p`
  have h1 : ∑ m ∈ range p, (legendreSym p m : GaussianInt) * ((m ^ 2 % p : ℕ) : GaussianInt) =
      ∑ x : ZMod p, χ (x ^ 2) * (((x ^ 2).val : ℕ) : GaussianInt) := by
    rw [sum_zmod_eq_sum_range]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    have hval : (((m : ZMod p)) ^ 2).val = m ^ 2 % p := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    have hleg : legendreSym p (m : ℤ) = quadraticChar (ZMod p) (m : ZMod p) := by
      rw [BandParity.quadraticChar_eq_legendreSym, ZMod.val_cast_of_lt hm']
    rw [hval, hleg, quadraticChar_eq_char_sq hχ hp8 hp5, map_pow]
  -- fibres of squaring
  have h2 : ∑ x : ZMod p, χ (x ^ 2) * (((x ^ 2).val : ℕ) : GaussianInt) =
      ∑ y : ZMod p, ((quadraticChar (ZMod p) y + 1 : ℤ) : GaussianInt) *
        (χ y * ((y.val : ℕ) : GaussianInt)) := by
    rw [← sum_fiberwise (s := univ) (g := fun x : ZMod p => x ^ 2)]
    refine sum_congr rfl fun y _ => ?_
    have hcard : ((univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℤ) =
        quadraticChar (ZMod p) y + 1 := by
      rw [← quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp2) y, Set.toFinset_ofPred]
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul, ← hcard]
    push_cast; ring
  -- the trace
  have h3 : ∑ y : ZMod p, ((quadraticChar (ZMod p) y + 1 : ℤ) : GaussianInt) *
      (χ y * ((y.val : ℕ) : GaussianInt)) = star (T χ) + T χ := by
    rw [T, star_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    rw [add_mul, ← mul_assoc, quadraticChar_mul_char hχ hp8 hp5, star_mul', one_mul]
    have hs : ∀ n : ℕ, star (n : GaussianInt) = (n : GaussianInt) := fun n => by ext <;> simp
    rw [hs]
  rw [h1, h2, h3, BandParity.T_eq' hχ hp5]
  ext <;> simp [BandParity.gi] <;> ring

/-- **The cross-level identity** (Paper V, Theorem crosslevel at level four): `p` divides
`∑_{m<p} (m/p) m²`, and `2k = p⁻¹ ∑_{m<p} (m/p) m² - ∑_{m<p} (m/p) ⌊m²/p⌋`. -/
theorem cross_level :
    (p : ℤ) ∣ ∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2 ∧
      2 * k χ = (∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2) / p -
        ∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) := by
  have hmod' : ∑ m ∈ range p, legendreSym p m * ((m ^ 2 % p : ℕ) : ℤ) = 2 * p * k χ := by
    have h := congrArg Zsqrtd.re (show ((∑ m ∈ range p, legendreSym p m * ((m ^ 2 % p : ℕ) : ℤ) : ℤ) :
        GaussianInt) = ((2 * p * k χ : ℤ) : GaussianInt) by
      push_cast; exact sum_legendre_mod hχ hp8 hp5)
    simpa only [Zsqrtd.re_intCast] using h
  have hsplit : ∑ m ∈ range p, legendreSym p m * (m : ℤ) ^ 2 =
      p * ∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) + 2 * p * k χ := by
    rw [← hmod', mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    have := Nat.div_add_mod (m ^ 2) p
    have h' : ((m : ℤ) ^ 2) = p * ((m ^ 2 / p : ℕ) : ℤ) + ((m ^ 2 % p : ℕ) : ℤ) := by
      exact_mod_cast this.symm
    rw [h']; ring
  have hpos : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨⟨∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) + 2 * k χ, by rw [hsplit]; ring⟩, ?_⟩
  rw [hsplit, show (p : ℤ) * ∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) + 2 * p * k χ =
    p * (∑ m ∈ range p, legendreSym p m * ((m ^ 2 / p : ℕ) : ℤ) + 2 * k χ) by ring,
    Int.mul_ediv_cancel_left _ hpos]
  ring

end Quartic

end QuarticBridge
