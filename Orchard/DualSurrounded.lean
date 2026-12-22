import Orchard.DualSectors

/-!
# Triangular sectors with three triangular neighbours

No triangle surrounded by triangles can have two ordinary corners
when more than one point is off every line. A surrounded triangle
with one ordinary and two regular corners extends across its base.
Among the eight sectors at an ordinary intersection, at most four
have this property.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual
open RealRows (line_le_max)

variable {S A : Finset Point} {p q a : Point}

def Surrounded (S A : Finset Point) : Prop :=
  ∀ p ∈ sides S A, Tri S (flip A p)

def NoHigh (S A : Finset Point) : Prop :=
  ∀ p ∈ sides S A, ∀ q ∈ sides S A, p ≠ q → (pointsOn S (line p q)).card ≤ 3

def interiorCorners (S : Finset Point) (p q : Point) :=
  (corners S p q).filter fun A => Surrounded S A ∧ NoHigh S A

theorem corner_pair (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : (pointsOn S (line p q)).card ≤ 2) : pointsOn S (line p q) = {p,q} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff,mem_pointsOn]
    exact ⟨⟨hp,left_mem_line _ _⟩,hq,right_mem_line _ _⟩
  · simpa [hpq] using ho

theorem Tri.ordinary_side (ht : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) : q ∈ sides S (flip A p) := by
  obtain ⟨x,hx,he⟩ : ∃ x, Weak S A x ∧ ∀ t, val t x = 0 ↔ t ∈ line p q := by
    rcases ht.vertex hp hq hpq with hw|hw
    · exact ⟨_,hw,fun _ => cross_zero⟩
    · exact ⟨_,hw,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  have hp' := (he p).mpr (left_mem_line _ _)
  obtain ⟨r,hr,hrp,hr'⟩ := second_side (flip_chamber hp) (hx.flip hp') hp'
    ((he q).mpr (right_mem_line _ _)) hpq.symm (sides_subset _ _ hq)
  have hm : r ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨sides_subset _ _ hr,(he r).mp hr'⟩
  rw [ho,mem_insert,mem_singleton] at hm
  rwa [← hm.resolve_left hrp]

theorem Face.second_large (h : Face S A p q a) (hs : Spans S)
    (hn : maxLine S + 4 < S.card) (ho : pointsOn S (line p q) = {p,q})
    (ht : Tri S (flip A p)) : 3 ≤ (pointsOn S (line p a)).card := by
  by_contra! hl
  have hp := sides_subset _ _ h.first
  have hm := corner_pair hp (sides_subset _ _ h.third) h.pr (by omega)
  have hq' := h.tri.ordinary_side h.first h.second h.pq ho
  have ha' := h.tri.ordinary_side h.first h.third h.pr hm
  have he : ∃ t ∈ S, t ∉ line q a ∧ (t ∈ A ↔ t ∈ flip A p) := by
    by_contra! he
    have hu : S ⊆ insert p (pointsOn S (line q a)) := by
      intro t ht
      rcases eq_or_ne t p with rfl|hne
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_pointsOn.mpr ⟨ht,by_contra fun hl => by
        have := he t ht hl
        rw [mem_flip hne] at this
        tauto⟩)
    have hc := (card_le_card hu).trans (card_insert_le _ _)
    have hmax := line_le_max (show 2 ≤ S.card by omega) (l := line q a) ⟨q,a,h.qr,rfl⟩
    omega
  have hh := same_ray h.tri ht h.second h.third hq' ha' h.qr he hp (h.cycle.outside hs)
  simp at hh

theorem pair_reverse (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q}) :
    pointsOn S (line q p) = {q,p} := by
  rw [← line_unique (l := line p q) ⟨p,q,hpq,rfl⟩ (right_mem_line _ _)
    (left_mem_line _ _) hpq.symm,ho,pair_comm]

theorem interior_wing (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ interiorCorners S p q) :
    Wing S A p q ∧ flip A p ∈ corners S p q ∧ flip A q ∈ corners S p q := by
  obtain ⟨hm,ht,hsmall⟩ := mem_filter.mp ha
  obtain ⟨_,h,hp,hq⟩ := mem_filter.mp hm
  obtain ⟨r,hr,hrp,hrq,_⟩ := h.third hp hq hpq
  have hf : Face S A p q r := ⟨h,hp,hq,hr,hpq,hrp.symm,hrq.symm⟩
  have ho' := pair_reverse hpq ho
  refine ⟨⟨r,hf,ht _ hr,?_,?_⟩,mem_filter.mpr ⟨flip_chamber hp,ht _ hp,flip_side hp,
    h.ordinary_side hp hq hpq ho⟩,mem_filter.mpr ⟨flip_chamber hq,ht _ hq,
    h.ordinary_side hq hp hpq.symm ho',flip_side hq⟩⟩
  · rw [← line_unique (l := line p r) ⟨p,r,hrp.symm,rfl⟩ (right_mem_line _ _)
      (left_mem_line _ _) hrp]
    exact le_antisymm (hsmall _ hp _ hr hrp.symm) (hf.second_large hs hn ho (ht _ hp))
  · rw [← line_unique (l := line q r) ⟨q,r,hrq.symm,rfl⟩ (right_mem_line _ _)
      (left_mem_line _ _) hrq]
    exact le_antisymm (hsmall _ hq _ hr hrq.symm)
      (hf.cycle.swap.second_large hs hn ho' (ht _ hq))

theorem interior_le_four (hs : Spans S) (hn : maxLine S + 4 < S.card) (hpq : p ≠ q)
    (ho : pointsOn S (line p q) = {p,q}) : (interiorCorners S p q).card ≤ 4 := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  let T := sectors S p q
  let w := fun A => if A ∈ interiorCorners S p q then 1 else 0
  have hh (A : Finset Point) : w A + w (oppositeSector A p q) ≤ 1 := by
    unfold w
    split_ifs with ha hd
    · obtain ⟨hw,hB,hC⟩ := interior_wing hs hn hpq ho ha
      exact (opposite_wings hs hn hw (interior_wing hs hn hpq ho hd).1 hB hC).elim
    all_goals decide
  have ht := sum_le_sum (s := T) (fun A _ => hh A)
  have hw : ∑ A ∈ T, w A = (interiorCorners S p q).card := by
    unfold w
    rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr]
    exact (filter_subset _ _).trans (corners_sectors hpq)
  have hw' : ∑ A ∈ T, w (oppositeSector A p q) = (interiorCorners S p q).card :=
    (sector_sum hp (left_mem_line p q) (fun A => w (flip A q))).trans
      ((sector_sum hq (right_mem_line p q) w).trans hw)
  rw [sum_add_distrib,hw',hw,←card_eq_sum_ones] at ht
  have : T.card ≤ 8 := sectors_le ho
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Tri.ordinary_side
#print axioms Orchard.Dual.Face.second_large
#print axioms Orchard.Dual.interior_le_four
