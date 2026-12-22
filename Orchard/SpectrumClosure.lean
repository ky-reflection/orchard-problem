import Orchard.SmoothTranslation

/-!
# Three reflections on a finite pivot set

A row with a successful partner exhibits its pivot as a completion.
The composition of three reflections has loss bounded by the sum of
the three row losses. This gives a finite closed set even when the
ambient group is infinite.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A B : Finset G} {b : ℕ}

def completionHull (κ : G) (A : Finset G) : Finset G :=
  (A ×ˢ A).image fun a => κ - (a.1 + a.2)

@[simp] theorem mem_completionHull {z : G} :
    z ∈ completionHull κ A ↔ ∃ x ∈ A, ∃ y ∈ A, κ - (x + y) = z := by
  simp [completionHull, and_assoc]

theorem mem_completionHull_of_loss {x : G} (hx : (missingRow κ A x).card < A.card) :
    x ∈ completionHull κ A := by
  have h := card_filter_add_card_filter_not (s := A) (fun y => κ - (x + y) ∈ A)
  unfold missingRow at hx
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A.filter fun y => κ - (x + y) ∈ A).card by omega)
  obtain ⟨hy, hz⟩ := mem_filter.mp hy
  exact mem_completionHull.mpr ⟨y, hy, _, hz, by abel⟩

theorem card_missingRow_three (κ : G) (A : Finset G) (x y z : G) :
    (missingRow κ A (x-y+z)).card ≤
      (missingRow κ A x).card + (missingRow κ A y).card + (missingRow κ A z).card := by
  let R := fun t => κ - (z + t)
  have hs : missingRow κ A (x-y+z) ⊆ (lostBy A (y-x)).image R ∪ missingRow κ A z := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    by_cases hz : R t ∈ A
    · refine mem_union.mpr (.inl (mem_image.mpr ⟨R t, mem_lostBy.mpr ⟨hz, ?_⟩, ?_⟩))
      · rwa [show R t + (y-x) = κ - (x-y+z+t) by unfold R; abel]
      · unfold R
        abel
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ht, hz⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (card_lostBy_sub_le_rows κ A x y)) _))

/-- This finset version of the reflection argument keeps the universe of
the ambient group arbitrary. -/
theorem completionHull_closed (hd : 3*b < A.card)
    (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ b) :
    A ⊆ completionHull κ A ∧ CompletionClosed κ (completionHull κ A) := by
  have hp {x z : G} (hx : x ∈ A) (hz : z ∈ completionHull κ A) :
      κ - (x + z) ∈ completionHull κ A := by
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_completionHull.mp hz
    rw [show κ - (x + (κ - (a+c))) = a-x+c by abel]
    have ht := card_missingRow_three κ A a x c
    have h₁ := hr _ ha
    have h₂ := hr _ hx
    have h₃ := hr _ hc
    exact mem_completionHull_of_loss (by omega)
  constructor
  · intro x hx
    have := hr _ hx
    exact mem_completionHull_of_loss (by omega)
  · intro x hx z hz
    obtain ⟨a, ha, _, _, _⟩ := mem_completionHull.mp hx
    obtain ⟨b, hb, c, hc, he⟩ := mem_completionHull.mp (hp ha hx)
    have he' : x = b - a + c := by
      rw [show x = κ - (a + (κ - (a + x))) by abel, ← he]
      abel
    have h := hp hb (hp ha (hp hc hz))
    rw [he', show κ - (b - a + c + z) = κ - (b + (κ - (a + (κ - (c + z))))) by abel]
    exact h

/-- Restricting the set to a closed coset can only lower the loss of a pivot inside it. -/
theorem CompletionClosed.missingRow_inter_subset {x : G}
    (h : CompletionClosed κ B) (hx : x ∈ B) (A : Finset G) :
    missingRow κ (A ∩ B) x ⊆ missingRow κ A x := by
  intro y hy
  obtain ⟨hy, hn⟩ := mem_filter.mp hy
  obtain ⟨hy, hb⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨hy, fun ha => hn (mem_inter.mpr ⟨ha, h _ hx _ hb⟩)⟩

/-- Deleting points can increase any row loss by at most the number deleted. -/
theorem card_missingRow_trim (κ x : G) (h : B ⊆ A) :
    (missingRow κ B x).card ≤ (missingRow κ A x).card + (A \ B).card := by
  let R := fun y => κ - (x+y)
  have hs : missingRow κ B x ⊆ missingRow κ A x ∪ (A \ B).image R := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    by_cases ha : R y ∈ A
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨R y, mem_sdiff.mpr ⟨ha, hn⟩, by unfold R; abel⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h hy, ha⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end Orchard

#print axioms Orchard.completionHull_closed
#print axioms Orchard.CompletionClosed.missingRow_inter_subset
#print axioms Orchard.card_missingRow_trim
