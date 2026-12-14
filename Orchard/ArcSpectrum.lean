import Orchard.ArcCharacter
import Orchard.ArcCoset
import Orchard.SpectrumHull
import Mathlib.Data.Finset.Preimage

/-!
# From the geometric grid count to angular labels

The labels are unit complex numbers on the original coordinates.
On the generated coset they preserve equal sums, and every successful
triple has the same label product. The projection estimate is used
only if that coset is finite.
-/

noncomputable section
open scoped Classical

namespace Orchard

open Finset OrchardFibre

variable {G : Type*} [AddCommGroup G]

structure ArcLabel (κ : G) (U P : Finset G) (r : ℤ) (f : G → ℂ) (τ : ℂ) : Prop where
  unit : ∀ x, ‖f x‖ = 1
  target : ‖τ‖ = 1
  modulus : (r : ℝ) ≤ 3 * ‖∑ x ∈ U, f x‖
  nonconstant : ∃ x ∈ P, ∃ y ∈ P, f x ≠ f y
  pairs : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ U, x+y = z+t → f x * f y = f z * f t
  triple : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x+y+z = κ → f x * f y * f z = τ

/-- Values outside the coset are never used in a pair or triple identity. -/
def translatedLabel (H : AddSubgroup G) (p : G) (χ : AddChar H ℂ) (x : G) : ℂ :=
  if hx : x - p ∈ H then χ ⟨x-p, hx⟩ else 1

variable [DecidableEq G] {w : Frame} {κ p : G} {A : Finset G} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ} {H : AddSubgroup G}

theorem translatedLabel_nonconstant (hp : p ∈ arcPivots w κ A)
    (χ : AddChar (arcGroup w κ A p) ℂ) (hχ : χ ≠ 0) :
    ∃ x ∈ arcPivots w κ A, ∃ y ∈ arcPivots w κ A,
      translatedLabel _ p χ x ≠ translatedLabel _ p χ y := by
  by_contra! hn
  have hp' : translatedLabel _ p χ p = 1 := by
    unfold translatedLabel
    rw [sub_self, dite_eq_left (AddSubgroup.zero_mem _)]
    exact χ.map_zero_eq_one
  apply hχ
  ext z
  change χ z = 1
  refine AddSubgroup.closure_induction
    (p := fun x hx => χ ⟨x, hx⟩ = 1) ?_ ?_ ?_ ?_ z.property
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have he := (hn y hy p hp).trans hp'
    unfold translatedLabel at he
    rwa [dite_eq_left (mem_arcCore.mp (pivots_subset_arcCore w κ A p hy)).2] at he
  · exact χ.map_zero_eq_one
  · intro x y hx hy h₁ h₂
    change χ (⟨x,hx⟩ + ⟨y,hy⟩) = 1
    rw [AddChar.map_add_eq_mul, h₁, h₂, one_mul]
  · intro x hx h₁
    change χ (-⟨x,hx⟩) = 1
    rw [AddChar.map_neg_eq_inv, h₁, inv_one]

omit [DecidableEq G] in
theorem translatedLabel_pairs (χ : AddChar H ℂ) {x y z t : G}
    (hx : x-p ∈ H) (hy : y-p ∈ H) (hz : z-p ∈ H) (ht : t-p ∈ H) (he : x+y = z+t) :
    translatedLabel H p χ x * translatedLabel H p χ y =
      translatedLabel H p χ z * translatedLabel H p χ t := by
  unfold translatedLabel
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, dite_eq_left ht,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  apply Subtype.ext
  change x-p+(y-p) = z-p+(t-p)
  rw [show x-p+(y-p) = x+y-(p+p) by abel, he]
  abel

omit [DecidableEq G] in
theorem translatedLabel_triple (χ : AddChar H ℂ) {x y z : G}
    (hx : x-p ∈ H) (hy : y-p ∈ H) (hz : z-p ∈ H)
    (hc : κ-(p+p)-p ∈ H) (he : x+y+z = κ) :
    translatedLabel H p χ x * translatedLabel H p χ y * translatedLabel H p χ z =
      χ ⟨κ-(p+p)-p, hc⟩ := by
  unfold translatedLabel
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  apply Subtype.ext
  change x-p+(y-p)+(z-p) = κ-(p+p)-p
  rw [← he]
  abel

/-- The finite input is expressed on the retained set of originals,
with no character, interval, or angle in the hypotheses. -/
def ArcMarked (w : Frame) (κ : G) (A : Finset G) (p : G) (H : AddSubgroup G) : Prop :=
  ∀ _ : Fintype H, ∃ B : ℤ, w.Marked (A \ arcCore A H p).card (Fintype.card H) B
    (missingPairs κ (arcCore A H p)).card

theorem ArcBudget.character (h : ArcBudget w κ A k D degree) (hw : w.Ready)
    (hp : p ∈ arcPivots w κ A) (hm : ArcMarked w κ A p (arcGroup w κ A p)) :
    ∃ (f : G → ℂ) (τ : ℂ), ArcLabel κ (arcCore A (arcGroup w κ A p) p)
      (arcPivots w κ A) w.r f τ := by
  let H := arcGroup w κ A p
  let U := arcCore A H p
  have hs := pivots_subset_arcCore w κ A p
  have hc := h.core_closed hw hs
  have ho : (A \ U).card ≤ 1 := h.core_outside hw hs
  have hU : U ⊆ A := filter_subset _ _
  have hg : AddGroup.FG H := arcGroup_fg w κ A p
  let t : H := ⟨κ-(p+p)-p,hc⟩
  let g : H → G := fun x => (x : G) + p
  have hi : Function.Injective g := fun _ _ he => Subtype.ext (add_right_cancel he)
  have he (x y : H) : g (t - (x+y)) = κ - (g x + g y) := by
    change κ-(p+p)-p-((x : G)+(y : G))+p = κ-((x : G)+p+((y : G)+p))
    abel
  let T := U.preimage g hi.injOn
  have hT : T.image g = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_preimage.mp hy
    intro hx
    let y : H := ⟨x-p, (mem_arcCore.mp hx).2⟩
    have hy : g y = x := sub_add_cancel _ _
    exact mem_image.mpr ⟨y, mem_preimage.mpr (by rw [hy]; exact hx), hy⟩
  have hsize : (T.card : ℤ) = w.m - (A \ U).card := by
    rw [← card_image_of_injective T hi, hT, ← h.size, card_sdiff_of_subset hU,
      Nat.cast_sub (card_le_card hU)]
    omega
  obtain ⟨_, h₁, _, _, _, h₂, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ := hw
  have ha : T.Nonempty := card_pos.mp (by omega)
  have hr : w.r < 3 * (T.card : ℤ) := by omega
  obtain ⟨χ, hχ, hn, hsum⟩ := exists_angular_character t T ha hr (by
    intro F
    obtain ⟨B, hB⟩ := hm F
    obtain ⟨h₃, h₄⟩ := hspec _ _ _ _ hB
    have hmiss : (missingPairs t T).card = (missingPairs κ U).card := by
      rw [← card_missingPairs_image g hi he T, hT]
    rw [hmiss, hsize]
    exact ⟨Int.ofNat_lt.mp (by rw [hsize]; exact h₃), h₄⟩)
  refine ⟨translatedLabel H p χ, χ t, ?_, hn _, ?_,
    translatedLabel_nonconstant hp χ hχ, ?_, ?_⟩
  · intro x
    unfold translatedLabel
    split
    · exact hn _
    · exact norm_one
  · change (w.r : ℝ) ≤ 3 * ‖∑ x ∈ U, translatedLabel H p χ x‖
    rw [← hT, sum_image hi.injOn]
    have hl (x : H) : translatedLabel H p χ (g x) = χ x := by
      unfold translatedLabel g
      rw [add_sub_cancel_right, dite_eq_left x.property]
    simpa only [hl, characterSum] using hsum
  · exact fun _ hx _ hy _ hz _ ht heq => translatedLabel_pairs χ (mem_arcCore.mp hx).2
      (mem_arcCore.mp hy).2 (mem_arcCore.mp hz).2 (mem_arcCore.mp ht).2 heq
  · exact fun _ hx _ hy _ hz heq => translatedLabel_triple χ (mem_arcCore.mp hx).2
      (mem_arcCore.mp hy).2 (mem_arcCore.mp hz).2 hc heq

end Orchard

#print axioms Orchard.translatedLabel_nonconstant
#print axioms Orchard.translatedLabel_pairs
#print axioms Orchard.translatedLabel_triple
#print axioms Orchard.ArcBudget.character
