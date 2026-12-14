import Orchard.ArcBoxBudget

/-!
# Finite partitions used by the two common-label cases

The two distinguished blocks X and Y may themselves be unions of
fibres. The remaining inside points form L, and O is the omitted set.
-/

namespace Orchard

open Finset

variable {G : Type*} [DecidableEq G] {A I O X Y L Z : Finset G}

structure ArcSplit (A I O X Y L : Finset G) : Prop where
  sub : I ⊆ A
  outside : O = A \ I
  left : X ⊆ I
  right : Y ⊆ I
  named : Disjoint X Y
  rest : L = I \ (X ∪ Y)

namespace ArcSplit

variable (p : ArcSplit A I O X Y L)
include p

theorem outer : O ⊆ A := p.outside ▸ sdiff_subset

theorem other : L ⊆ I := p.rest ▸ sdiff_subset

theorem apart : Disjoint I O := p.outside ▸ disjoint_sdiff_self_right

theorem apart' : Disjoint (X ∪ Y) L := p.rest ▸ disjoint_sdiff_self_right

theorem whole : I ∪ O = A := by rw [p.outside,union_sdiff_of_subset p.sub]

theorem inside : X ∪ Y ∪ L = I := by
  rw [p.rest,union_sdiff_of_subset (union_subset p.left p.right)]

theorem xout : Disjoint X O := p.apart.mono_left p.left
theorem yout : Disjoint Y O := p.apart.mono_left p.right
theorem lout : Disjoint L O := p.apart.mono_left p.other
theorem xrest : Disjoint X L := p.apart'.mono_left subset_union_left
theorem yrest : Disjoint Y L := p.apart'.mono_left subset_union_right

theorem locate {x : G} (hx : x ∈ I) : (x ∈ X ∨ x ∈ Y) ∨ x ∈ L := by
  rw [← p.inside] at hx
  simpa only [mem_union] using hx

theorem left_or_right {x : G} (hx : x ∈ A) : x ∈ I ∨ x ∈ O := by
  rw [← p.whole] at hx
  exact mem_union.mp hx

theorem add_card :
    (X.card:ℤ)+Y.card+L.card+O.card = A.card := by
  rw [← p.whole,card_union_of_disjoint p.apart,← p.inside,
    card_union_of_disjoint p.apart',card_union_of_disjoint p.named]
  push_cast
  rfl

theorem add_sum {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∑ x ∈ X, f x + ∑ x ∈ Y, f x + ∑ x ∈ L, f x + ∑ x ∈ O, f x = ∑ x ∈ A, f x := by
  rw [← sum_union p.named,← sum_union p.apart',p.inside,← sum_union p.apart,p.whole]

theorem add_boxes [AddCommGroup G] (κ : G) (V W : Finset G) :
    arcN κ X V W + arcN κ Y V W + arcN κ L V W + arcN κ O V W = arcN κ A V W := by
  rw [← arcN_split _ p.named,← arcN_split _ p.apart',p.inside,← arcN_split _ p.apart,p.whole]

theorem subset_named (h : Z ⊆ X ∪ Y) : Z ⊆ I := h.trans (union_subset p.left p.right)

end ArcSplit
end Orchard

#print axioms Orchard.ArcSplit.add_card
#print axioms Orchard.ArcSplit.add_sum
#print axioms Orchard.ArcSplit.add_boxes
