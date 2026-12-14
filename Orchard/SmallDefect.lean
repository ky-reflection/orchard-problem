import Orchard.SmoothUpper

/-!
# Defects of a finite set of smooth labels

The relation `D` records ordered distinct pairs that do not lie on exact
three-point lines of the entire configuration. A completion missing from
the smooth labels can evade this charge on the diagonal, or by using
one of the `k` points outside the smooth labels.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure SmoothBudget (κ : G) (A : Finset G) (k : ℕ) (D : Finset (G × G)) : Prop where
  subset : D ⊆ A.offDiag
  symm : ∀ x y, (x, y) ∈ D → (y, x) ∈ D
  card : D.card + 8 ≤ 2 * (A.card + k)
  row : ∀ x ∈ A, ((missingRow κ A x).filter fun y => (x, y) ∉ D).card ≤ k + 1

variable {κ : G} {A X : Finset G} {k : ℕ} {D : Finset (G × G)}

/-- The failures not charged to `D` in the rows indexed by `X`. -/
def unchargedRows (κ : G) (A : Finset G) (D : Finset (G × G)) (X : Finset G) :
    Finset (G × G) :=
  (missingPairs κ A).filter fun a => a.1 ∈ X ∧ a ∉ D

theorem SmoothBudget.uncharged_le (h : SmoothBudget κ A k D) (hX : X ⊆ A) :
    (unchargedRows κ A D X).card ≤ (k + 1) * X.card := by
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ ha => (mem_filter.mp ha).2.1)
  intro x hx
  refine le_trans ?_ (h.row x (hX hx))
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨y, z⟩ ha
    obtain ⟨hp, he⟩ := mem_filter.mp ha
    change y = x at he
    subst y
    obtain ⟨hm, _, hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr (mem_missingPairs.mp hm).2, hn⟩
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

theorem SmoothBudget.missingPairs_le (h : SmoothBudget κ A k D) :
    ((missingPairs κ A).card : ℤ) ≤ (A.card : ℤ) * (k + 3) + 2 * k - 8 := by
  have hs : missingPairs κ A ⊆ D ∪ unchargedRows κ A D A := by
    intro a ha
    by_cases hd : a ∈ D
    · exact mem_union.mpr (.inl hd)
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha, (mem_missingPairs.mp ha).1, hd⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  have hc := h.card
  have hu := h.uncharged_le (Subset.refl A)
  rw [Nat.mul_comm, Nat.mul_add] at hu
  rw [mul_add]
  omega

end Orchard

#print axioms Orchard.SmoothBudget.uncharged_le
#print axioms Orchard.SmoothBudget.missingPairs_le
