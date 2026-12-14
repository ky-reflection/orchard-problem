import Orchard.SmoothTranslation
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# A dense pivot set cannot fit in an open semicircle

A real-valued function preserving equal pair sums on a set with fewer
than one third failures in each row must be constant. For a character
in an open semicircle, the principal argument has this property after
rotation. This version does not require choosing discrete cyclic labels.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A : Finset G} {b : ℕ}

/-- Two pivots have a common partner whose image under the second
reflection is also successful at the first. -/
theorem exists_double_partner (hd : 3*b < A.card)
    (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ b) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ z ∈ A, κ - (x + z) ∈ A ∧ κ - (y + z) ∈ A ∧ κ - (x + (κ - (y + z))) ∈ A := by
  by_contra hn
  let X := missingRow κ A x
  let Y := missingRow κ A y
  let Z := X.image fun z => κ - (y + z)
  have hs : A ⊆ X ∪ Y ∪ Z := by
    intro z hz
    by_cases h₁ : κ - (x + z) ∈ A
    · by_cases h₂ : κ - (y + z) ∈ A
      · have h₃ : κ - (x + (κ - (y + z))) ∉ A := fun h => hn ⟨z, hz, h₁, h₂, h⟩
        exact mem_union.mpr (.inr (mem_image.mpr
          ⟨κ - (y + z), mem_filter.mpr ⟨h₂, h₃⟩, by abel⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hz, h₂⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hz, h₁⟩))))
  have h₁ : X.card ≤ b := hr _ hx
  have h₂ : Y.card ≤ b := hr _ hy
  have h₃ : Z.card ≤ X.card := card_image_le
  have h₄ := (card_le_card hs).trans (card_union_le (X ∪ Y) Z)
  have h₅ := card_union_le X Y
  omega

/-- No nonconstant real projection can preserve the pair-sum relations. -/
theorem constant_of_preserves_pair_sums (hd : 3*b < A.card)
    (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ b) (f : G → ℝ)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b = c+d → f a + f b = f c + f d) :
    ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  intro x hx y hy
  obtain ⟨p, hp, hmin⟩ := exists_min_image A f ⟨x, hx⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image A f ⟨x, hx⟩
  obtain ⟨z, hz, hpz, hqz, hz'⟩ := exists_double_partner hd hr hp hq
  obtain ⟨w, hw, hqw, hpw, hw'⟩ := exists_double_partner hd hr hq hp
  have h₁ := hf _ hp _ hpz _ hq _ hqz (by abel)
  have h₂ := hf _ hp _ hpw _ hq _ hqw (by abel)
  have h₃ := hf _ hz _ hpz _ hqz _ hz' (by abel)
  have h₄ := hf _ hw _ hqw _ hpw _ hw' (by abel)
  have h₅ := hf _ hz _ hpz _ hw _ hpw (by abel)
  have he : f q ≤ f p := by
    linarith only [h₁, h₂, h₃, h₄, h₅, hmin _ hqz, hmax _ hpz, hmin _ hqw, hmax _ hpw,
      hmax _ hz', hmin _ hw']
  exact le_antisymm ((hmax _ hx).trans (he.trans (hmin _ hy)))
    ((hmax _ hy).trans (he.trans (hmin _ hx)))

/-- Every rotation of a nonconstant character has a nonpositive real part
at some pivot. The coefficient may have arbitrary modulus. -/
theorem exists_nonpos_character [Finite G] (hd : 3*b < A.card)
    (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ b) (χ : AddChar G ℂ)
    (hne : ∃ x ∈ A, ∃ y ∈ A, χ x ≠ χ y) (w : ℂ) :
    ∃ x ∈ A, (χ x * w).re ≤ 0 := by
  by_contra! hpos
  let z := fun x => χ x * w
  have hz (x : G) (hx : x ∈ A) : z x ≠ 0 := by
    intro he
    have hp : 0 < (z x).re := hpos _ hx
    rw [he, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hl (x : G) (hx : x ∈ A) : |(z x).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (hpos _ hx))
  have hadd (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) :
      (z x * z y).arg = (z x).arg + (z y).arg := by
    apply Complex.arg_mul (hz x hx) (hz y hy)
    obtain ⟨hx₁, hx₂⟩ := abs_lt.mp (hl x hx)
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp (hl y hy)
    constructor <;> linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  have harg : (z x).arg = (z y).arg := by
    apply constant_of_preserves_pair_sums hd hr (fun a => (z a).arg) _ x hx y hy
    intro a ha b hb c hc d hd he
    rw [← hadd a ha b hb, ← hadd c hc d hd]
    have hm : χ a * χ b = χ c * χ d := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, he]
    unfold z
    rw [mul_mul_mul_comm, hm, mul_mul_mul_comm]
  have hnorm : ‖z x‖ = ‖z y‖ := by simp [z]
  have hw : w ≠ 0 := fun hw => hz _ hx (by simp [z, hw])
  exact hxy (mul_right_cancel₀ hw (Complex.ext_norm_arg hnorm harg))

end Orchard

#print axioms Orchard.exists_double_partner
#print axioms Orchard.constant_of_preserves_pair_sums
#print axioms Orchard.exists_nonpos_character
