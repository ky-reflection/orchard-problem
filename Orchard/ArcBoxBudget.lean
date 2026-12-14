import Orchard.ArcBox

/-!
# Defect costs of rectangles and rows

A successful triple is counted with both orders of the last two
coordinates. The degree budget pays for ordered failures outside
the at most k exact exterior partners at each point.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ x : G} {A X Y Y' : Finset G} {w : OrchardFibre.Frame}
  {k : ℕ} {D : Finset (G × G)} {degree : G → ℤ}

def arcRectangle (D : Finset (G × G)) (X Y : Finset G) :=
  D.filter fun p => p.1 ∈ X ∧ p.2 ∈ Y

def arcDef (D : Finset (G × G)) (X Y : Finset G) : ℤ := (arcRectangle D X Y).card

omit [AddCommGroup G] in
@[simp] theorem mem_arcRectangle {p : G × G} :
    p ∈ arcRectangle D X Y ↔ p ∈ D ∧ p.1 ∈ X ∧ p.2 ∈ Y := mem_filter

omit [AddCommGroup G] in
theorem arcDef_nonneg (D : Finset (G × G)) (X Y : Finset G) :
    0 ≤ arcDef D X Y := Int.natCast_nonneg _

omit [AddCommGroup G] in
theorem arcDef_split (D : Finset (G × G)) (X : Finset G) (h : Disjoint Y Y') :
    arcDef D X (Y ∪ Y') = arcDef D X Y + arcDef D X Y' := by
  have he : arcRectangle D X (Y ∪ Y') = arcRectangle D X Y ∪ arcRectangle D X Y' := by
    ext p
    simp only [mem_arcRectangle,mem_union,and_or_left]
  have hd : Disjoint (arcRectangle D X Y) (arcRectangle D X Y') :=
    disjoint_left.mpr fun _ hx hx' =>
      disjoint_left.mp h (mem_arcRectangle.mp hx).2.2 (mem_arcRectangle.mp hx').2.2
  unfold arcDef
  rw [he,card_union_of_disjoint hd,Nat.cast_add]

theorem arcN_failure_sum (κ : G) (X A : Finset G) :
    (X.card:ℤ)*A.card - arcN κ X A A = ∑ x ∈ X, ((missingRow κ A x).card:ℤ) := by
  rw [sub_eq_iff_eq_add,arcN_rows,← sum_add_distrib]
  simp_rw [add_comm _ (arcN _ _ _ _),arcN_missing]
  rw [sum_const,nsmul_eq_mul]

namespace ArcBudget

variable (hb : ArcBudget w κ A k D degree)
include hb

theorem arcDef_swap (X Y : Finset G) : arcDef D X Y = arcDef D Y X := by
  unfold arcDef
  congr 1
  refine card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_
  · intro p hp
    obtain ⟨hp,hx,hy⟩ := mem_arcRectangle.mp hp
    exact mem_arcRectangle.mpr ⟨hb.smooth.symm _ _ hp,hy,hx⟩
  intro p hp
  obtain ⟨hp,hx,hy⟩ := mem_arcRectangle.mp hp
  exact ⟨p.swap,mem_arcRectangle.mpr ⟨hb.smooth.symm _ _ hp,hy,hx⟩,rfl⟩

theorem arcDef_le (hx : X ⊆ A) (Y : Finset G) :
    arcDef D X Y ≤ ∑ x ∈ X, degree x := by
  have hm : (↑(arcRectangle D X Y) : Set (G × G)).MapsTo Prod.fst ↑X :=
    fun _ hp => (mem_arcRectangle.mp hp).2.1
  unfold arcDef
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_le_sum
  intro x hm
  apply le_trans _ (hb.internal _ (hx hm))
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_arcRectangle.mp hp).1,he⟩

theorem box_cost (hx : X ⊆ A) (hy : Y ⊆ A) (hd : Disjoint X Y) :
    (X.card:ℤ)*(Y.card-w.k) - arcN κ X Y A ≤ arcDef D X Y := by
  let E := (offFailures κ A D).filter fun p => p.1 ∈ X
  have hs : X ×ˢ Y ⊆ arcBox κ X Y A ∪ arcRectangle D X Y ∪ E := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    by_cases hm : arcRefl κ p.1 p.2 ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_arcBox.mpr ⟨ha,hb,hm⟩))
    by_cases hp : p ∈ D
    · exact mem_union_left _ (mem_union_right _ (mem_arcRectangle.mpr ⟨hp,ha,hb⟩))
    have he : p.1 ≠ p.2 := fun he => disjoint_left.mp hd (he ▸ ha) hb
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_missingPairs.mpr ⟨hx ha,hy hb,hm⟩,he,hp⟩,ha⟩)
  have hu : E.card ≤ k*X.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ ha => (mem_filter.mp ha).2)
    intro x hm
    refine le_trans ?_ (hb.row x (hx hm))
    apply card_le_card
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩
  have hh := Int.ofNat_le.mpr ((card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hu)))
  rw [card_product,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hb.exterior] at hh
  unfold arcN arcDef
  linarith only [hh]

theorem box_degree (hx : x ∈ A) (hy : Y ⊆ A) (hd : x ∉ Y) :
    (Y.card:ℤ)-w.k-arcN κ {x} Y A ≤ degree x := by
  have hh := (hb.box_cost (singleton_subset_iff.mpr hx) hy
    (disjoint_singleton_left.mpr hd)).trans (hb.arcDef_le (singleton_subset_iff.mpr hx) Y)
  simpa only [card_singleton,Nat.cast_one,one_mul,sum_singleton] using hh

theorem box_rows (hx : X ⊆ A) :
    (X.card:ℤ)*(w.m-w.c) - arcN κ X A A ≤ ∑ x ∈ X, degree x := by
  have hh := sum_le_sum (s := X) fun _ hm => hb.row_bound (hx hm)
  rw [← arcN_failure_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hb.size] at hh
  linarith only [hh]

theorem box_total :
    (A.card:ℤ)*w.m - arcN κ A A A ≤ w.D := by
  rw [← hb.size,arcN_failure_sum,← Nat.cast_sum,← card_missingPairs_eq_sum]
  exact hb.failures

theorem box_minimum (hx : X ⊆ A) {u : ℤ} (hu : ∀ x ∈ X, u ≤ degree x) :
    (X.card:ℤ)*w.parity u ≤ ∑ x ∈ X, degree x := by
  have hh := sum_le_sum (s := X) fun _ hm => hb.rounded (hx hm) (hu _ hm)
  rwa [sum_const,nsmul_eq_mul] at hh

end ArcBudget
end Orchard

#print axioms Orchard.ArcBudget.arcDef_swap
#print axioms Orchard.ArcBudget.arcDef_le
#print axioms Orchard.ArcBudget.box_cost
#print axioms Orchard.ArcBudget.box_degree
#print axioms Orchard.ArcBudget.box_rows
#print axioms Orchard.ArcBudget.box_total
