import Orchard.SmoothCount

/-!
# Translation losses and missing pairs

A broken arrow is a point of the set that leaves the set under a
translation. An intact arrow and a broken arrow determine a failed
completion. The first coordinate of that failure tells which arrow
was used first, so the assignment is injective.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s : Finset G}

def missingRow (κ : G) (s : Finset G) (x : G) : Finset G :=
  s.filter fun y => κ - (x + y) ∉ s

theorem card_missingPairs_eq_sum (κ : G) (s : Finset G) :
    (missingPairs κ s).card = ∑ x ∈ s, (missingRow κ s x).card := by
  have h : (↑(missingPairs κ s) : Set (G × G)).MapsTo Prod.fst ↑s :=
    fun a hp => (mem_missingPairs.mp (show a ∈ missingPairs κ s from hp)).1
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro x hx
  symm
  apply card_bij (fun y _ => (x, y))
  · intro y hy
    exact mem_filter.mpr ⟨mem_missingPairs.mpr ⟨hx, mem_filter.mp hy⟩, rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨z, y⟩ h
    obtain ⟨hp, he⟩ := mem_filter.mp h
    change z = x at he
    subst z
    exact ⟨y, mem_filter.mpr (mem_missingPairs.mp hp).2, rfl⟩

theorem card_missingPairs_ge_rows {X : Finset G} (hX : X ⊆ s) {n : ℕ}
    (h : ∀ x ∈ X, n ≤ (missingRow κ s x).card) :
    X.card * n ≤ (missingPairs κ s).card := by
  rw [card_missingPairs_eq_sum]
  calc
    _ = ∑ _ ∈ X, n := by simp
    _ ≤ ∑ x ∈ X, (missingRow κ s x).card := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset hX

theorem exists_short_missingRow
    (hd : ((missingPairs κ s).card : ℤ) ≤ 3 * s.card - 8) :
    ∃ x ∈ s, (missingRow κ s x).card ≤ 2 := by
  by_contra! h
  have := card_missingPairs_ge_rows (κ := κ) (s := s) (Subset.refl s) (n := 3)
    (fun x hx => h x hx)
  omega

/-- Sources of broken arrows of translation by `g`. -/
def lostBy (s : Finset G) (g : G) : Finset G :=
  s.filter fun x => x + g ∉ s

@[simp] theorem mem_lostBy {x g : G} :
    x ∈ lostBy s g ↔ x ∈ s ∧ x + g ∉ s := mem_filter

@[simp] theorem lostBy_zero (s : Finset G) : lostBy s 0 = ∅ := by
  ext
  simp

theorem card_lostBy_add (s : Finset G) (g h : G) :
    (lostBy s (g + h)).card ≤ (lostBy s g).card + (lostBy s h).card := by
  have hs : lostBy s (g + h) ⊆ lostBy s g ∪ (lostBy s h).image (fun x => x - g) := by
    intro x hx
    obtain ⟨hm, hn⟩ := mem_lostBy.mp hx
    by_cases hg : x + g ∈ s
    · refine mem_union.mpr (.inr (mem_image.mpr ⟨x + g, ?_, add_sub_cancel_right _ _⟩))
      exact mem_lostBy.mpr ⟨hg, by rwa [add_assoc]⟩
    · exact mem_union.mpr (.inl (mem_lostBy.mpr ⟨hm, hg⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

@[simp] theorem card_lostBy_neg (s : Finset G) (g : G) :
    (lostBy s (-g)).card = (lostBy s g).card := by
  have h : (s.filter fun x => x + g ∈ s).card = (s.filter fun x => x + -g ∈ s).card := by
    apply card_bij (fun x _ => x + g)
    · intro x hx
      obtain ⟨hm, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨he, by simpa⟩
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro x hx
      obtain ⟨hm, he⟩ := mem_filter.mp hx
      exact ⟨x + -g, mem_filter.mpr ⟨he, by simpa⟩, by simp⟩
  have h₁ := card_filter_add_card_filter_not (s := s) (fun x => x + g ∈ s)
  have h₂ := card_filter_add_card_filter_not (s := s) (fun x => x + -g ∈ s)
  unfold lostBy
  omega

/-- A single arrow bounds translation loss by the two endpoint deficits. -/
theorem card_lostBy_sub_le_rows (κ : G) (s : Finset G) (x y : G) :
    (lostBy s (y - x)).card ≤ (missingRow κ s x).card + (missingRow κ s y).card := by
  let f := fun z => κ - (y + z)
  have h : lostBy s (y - x) ⊆ (missingRow κ s x).image f ∪ missingRow κ s y := by
    intro z hz
    obtain ⟨hm, hn⟩ := mem_lostBy.mp hz
    by_cases he : f z ∈ s
    · refine mem_union.mpr (.inl (mem_image.mpr ⟨f z, mem_filter.mpr ⟨he, ?_⟩, ?_⟩))
      · rwa [show κ - (x + f z) = z + (y - x) by unfold f; abel]
      · unfold f
        abel
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm, he⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

/-- The two rectangles estimate, proved by a single injection on ordered pairs. -/
theorem translation_product_le_missingPairs (κ : G) (s : Finset G) (g : G) :
    ((s.card : ℤ) - (lostBy s g).card) * (lostBy s g).card ≤ (missingPairs κ s).card := by
  let B := s.filter fun x => x + g ∈ s
  let f : G × G → G × G := fun a =>
    if κ - (a.1 + g + a.2) ∈ s then (a.1, κ - (a.1 + g + a.2)) else (a.2, a.1 + g)
  let r : G × G → G × G := fun b =>
    if b.1 + g ∈ s then (b.1, κ - (b.1 + g + b.2)) else (b.2 - g, b.1)
  have hi (a : G × G) (ha : a ∈ B ×ˢ lostBy s g) : r (f a) = a := by
    obtain ⟨hx, hy⟩ := mem_product.mp ha
    have hb := (mem_filter.mp hx).2
    have hl := (mem_lostBy.mp hy).2
    by_cases he : κ - (a.1 + g + a.2) ∈ s
    · simp only [f, r, ite_eq_left he, ite_eq_left hb]
      exact Prod.ext rfl (by dsimp; abel)
    · simp [f, r, he, hl]
  have h : (B ×ˢ lostBy s g).card ≤ (missingPairs κ s).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hx, hy⟩ := mem_product.mp ha
      obtain ⟨hm, hb⟩ := mem_filter.mp hx
      obtain ⟨hn, hl⟩ := mem_lostBy.mp hy
      by_cases he : κ - (a.1 + g + a.2) ∈ s
      · unfold f
        rw [ite_eq_left he]
        refine mem_missingPairs.mpr ⟨hm, he, ?_⟩
        change κ - (a.1 + (κ - (a.1 + g + a.2))) ∉ s
        rwa [show κ - (a.1 + (κ - (a.1 + g + a.2))) = a.2 + g by abel]
      · unfold f
        rw [ite_eq_right he]
        exact mem_missingPairs.mpr ⟨hn, hb, by simpa only [add_comm a.2 (a.1 + g)] using he⟩
    · intro a ha b hb he
      rw [← hi a ha, ← hi b hb, he]
  have hc : B.card + (lostBy s g).card = s.card := card_filter_add_card_filter_not _
  rw [card_product] at h
  rw [show (s.card : ℤ) - (lostBy s g).card = B.card by omega]
  exact_mod_cast h

end Orchard

#print axioms Orchard.card_missingPairs_eq_sum
#print axioms Orchard.card_lostBy_sub_le_rows
#print axioms Orchard.translation_product_le_missingPairs
