import Orchard.SmoothCoset

/-!
# Failures inside and outside a coset

Restricting the two coordinates of the missing-pair relation accounts
for the pairs crossing the coset boundary, in both orders. An outside
point cannot participate in a distinct triple if it is the only one.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s C X Y : Finset G}

/-- The completion is tested in the original set, even when the two inputs
are restricted to smaller sets. -/
def missingRectangle (κ : G) (s X Y : Finset G) : Finset (G × G) :=
  (X ×ˢ Y).filter fun a => κ - (a.1 + a.2) ∉ s

@[simp] theorem mem_missingRectangle {a : G × G} :
    a ∈ missingRectangle κ s X Y ↔ a.1 ∈ X ∧ a.2 ∈ Y ∧ κ - (a.1 + a.2) ∉ s := by
  simp only [missingRectangle, mem_filter, mem_product, and_assoc]

theorem missingRectangle_subset (κ : G) (hX : X ⊆ s) (hY : Y ⊆ s) :
    missingRectangle κ s X Y ⊆ missingPairs κ s := by
  intro a ha
  obtain ⟨hx, hy, hm⟩ := mem_missingRectangle.mp ha
  exact mem_missingPairs.mpr ⟨hX hx, hY hy, hm⟩

theorem card_missingRectangle_swap (κ : G) (s X Y : Finset G) :
    (missingRectangle κ s X Y).card = (missingRectangle κ s Y X).card := by
  apply card_bij (fun a _ => a.swap)
  · intro a ha
    obtain ⟨hx, hy, hn⟩ := mem_missingRectangle.mp ha
    refine mem_missingRectangle.mpr ⟨hy, hx, ?_⟩
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm a.2 a.1] using hn
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · intro a ha
    obtain ⟨hy, hx, hn⟩ := mem_missingRectangle.mp ha
    refine ⟨a.swap, mem_missingRectangle.mpr ⟨hx, hy, ?_⟩, rfl⟩
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm a.2 a.1] using hn

/-- If all successful completions belong to `E`, each row has at most `|E|` successes. -/
theorem card_missingRectangle_ge {E : Finset G}
    (h : ∀ x ∈ X, ∀ y ∈ Y, κ - (x + y) ∈ s → κ - (x + y) ∈ E) :
    (X.card : ℤ) * ((Y.card : ℤ) - E.card) ≤ (missingRectangle κ s X Y).card := by
  let P := (X ×ˢ Y).filter fun a => κ - (a.1 + a.2) ∈ s
  have hp : P.card ≤ (X ×ˢ E).card := by
    apply card_le_card_of_injOn (fun a => (a.1, κ - (a.1 + a.2)))
    · intro a ha
      obtain ⟨ha, hz⟩ := mem_filter.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp ha
      exact mem_product.mpr ⟨hx, h _ hx _ hy hz⟩
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ he
      simp only [Prod.mk.injEq, sub_right_inj] at he
      obtain ⟨rfl, he⟩ := he
      exact Prod.ext rfl (add_left_cancel he)
  have ht : P.card + (missingRectangle κ s X Y).card = (X ×ˢ Y).card :=
    card_filter_add_card_filter_not _
  rw [card_product] at hp ht
  rw [mul_sub]
  omega

/-- If the coset is not closed then even pairs inside it must complete outside it. -/
theorem SubAddClosed.missingPairs_ge_of_not_closed (h : SubAddClosed C)
    (hn : ¬ CompletionClosed κ C) (s : Finset G) :
    ((s ∩ C).card : ℤ) * (((s ∩ C).card : ℤ) - (s \ C).card) ≤ (missingPairs κ s).card := by
  have hi := inter_subset_left (s₁ := s) (s₂ := C)
  refine le_trans ?_ (Int.ofNat_le.mpr (card_le_card (missingRectangle_subset κ hi hi)))
  apply card_missingRectangle_ge
  intro x hx y hy hz
  exact mem_sdiff.mpr ⟨hz, fun hm =>
    hn (h.completionClosed_of_one (mem_inter.mp hx).2 (mem_inter.mp hy).2 hm)⟩

/-- The failures inside the retained part and both cross rectangles are disjoint. -/
theorem CompletionClosed.missingPairs_ge_cross (hc : CompletionClosed κ C) (s : Finset G) :
    ((missingPairs κ (s ∩ C)).card : ℤ) +
      2 * (s \ C).card * (((s ∩ C).card : ℤ) - (s \ C).card) ≤ (missingPairs κ s).card := by
  let B := s ∩ C
  let E := s \ C
  let R := missingRectangle κ s E B
  let T := missingRectangle κ s B E
  let P := missingPairs κ B
  have hB : B ⊆ s := inter_subset_left
  have hE : E ⊆ s := sdiff_subset
  have hp : P ⊆ missingPairs κ s := by
    intro a ha
    obtain ⟨hx, hy, hn⟩ := mem_missingPairs.mp ha
    exact mem_missingPairs.mpr ⟨hB hx, hB hy, fun hz =>
      hn (mem_inter.mpr ⟨hz, hc _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2⟩)⟩
  have hr : (E.card : ℤ) * ((B.card : ℤ) - E.card) ≤ R.card := by
    apply card_missingRectangle_ge
    intro x hx y hy hz
    refine mem_sdiff.mpr ⟨hz, fun hm => (mem_sdiff.mp hx).2 ?_⟩
    rw [add_comm x y] at hm
    exact (hc.mem_completion_iff (mem_inter.mp hy).2).mp hm
  have ht : R.card = T.card := card_missingRectangle_swap κ s E B
  have hpr : Disjoint P R := by
    apply disjoint_left.mpr
    intro a hp hr
    exact (mem_sdiff.mp (mem_missingRectangle.mp hr).1).2 (mem_inter.mp (mem_missingPairs.mp hp).1).2
  have hpt : Disjoint (P ∪ R) T := by
    apply disjoint_left.mpr
    intro a h ht
    have hn := (mem_sdiff.mp (mem_missingRectangle.mp ht).2.1).2
    rcases mem_union.mp h with hp | hr
    · exact hn (mem_inter.mp (mem_missingPairs.mp hp).2.1).2
    · exact hn (mem_inter.mp (mem_missingRectangle.mp hr).2.1).2
  have hall : P ∪ R ∪ T ⊆ missingPairs κ s :=
    union_subset (union_subset hp (missingRectangle_subset κ hE hB))
      (missingRectangle_subset κ hB hE)
  have h := card_le_card hall
  rw [card_union_of_disjoint hpt, card_union_of_disjoint hpr] at h
  change (P.card : ℤ) + 2 * E.card * ((B.card : ℤ) - E.card) ≤ _
  rw [mul_assoc]
  omega

/-- A distinct triple cannot contain exactly one point outside a closed coset. -/
theorem CompletionClosed.completionPairs_inter_eq (h : CompletionClosed κ C)
    (he : (s \ C).card ≤ 1) : completionPairs κ (s ∩ C) = completionPairs κ s := by
  have other {x y : G} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) (hn : x ∉ C) : y ∈ C := by
    by_contra hm
    exact hne (card_le_one_iff.mp he (mem_sdiff.mpr ⟨hx, hn⟩) (mem_sdiff.mpr ⟨hy, hm⟩))
  apply Subset.antisymm (completionPairs_mono κ inter_subset_left)
  rintro ⟨x, y⟩ ha
  obtain ⟨hx, hy, hz, hxy, hzx, hzy⟩ := mem_completionPairs.mp ha
  have hxc : x ∈ C := by
    by_contra hn
    have hyc := other hx hy hxy hn
    have hzc := other hx hz hzx.symm hn
    exact hn ((h.mem_completion_iff hyc).mp (by rwa [add_comm y x]))
  have hyc : y ∈ C := by
    by_contra hn
    exact hn ((h.mem_completion_iff hxc).mp (other hy hz hzy.symm hn))
  exact mem_completionPairs.mpr ⟨mem_inter.mpr ⟨hx, hxc⟩, mem_inter.mpr ⟨hy, hyc⟩,
    mem_inter.mpr ⟨hz, h _ hxc _ hyc⟩, hxy, hzx, hzy⟩

end Orchard

#print axioms Orchard.SubAddClosed.missingPairs_ge_of_not_closed
#print axioms Orchard.CompletionClosed.missingPairs_ge_cross
#print axioms Orchard.CompletionClosed.completionPairs_inter_eq
