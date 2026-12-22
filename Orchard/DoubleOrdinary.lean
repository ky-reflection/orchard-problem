import Orchard.QuadBridge

/-!
# Triangles with two ordinary corners

At a regular corner of such a triangle, the two adjacent faces
share a second support due to the ordinary corners. If both are
triangles, the signs of the ordinary sides force opposite rays there.
All but two original points would have to lie on one line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular line_le_max)

variable {S A : Finset Point} {p q x : Point}

theorem Face.double_ordinary (f : Face S A x p q) (hs : Spans S)
    (hn : maxLine S + 4 < S.card) (ho : pointsOn S (line p q) = {p,q})
    (ho' : pointsOn S (line p x) = {p,x})
    (hc : (pointsOn S (line q x)).card = 3) (ht : Tri S (flip A q)) :
    ¬ Tri S (flip A x) := by
  intro ht'
  obtain ⟨r,hr⟩ := Regular.third (sides_subset _ _ f.third) (sides_subset _ _ f.first)
    f.pr.symm hc
  have hp := f.tri.ordinary_side f.third f.second f.qr.symm (pair_reverse f.qr ho)
  have hp' := f.tri.ordinary_side f.first f.second f.pq (pair_reverse f.pq.symm ho')
  have hrq := f.tri.rotate f.third f.first hr
  have hrx := f.tri.rotate f.first f.third hr.swap
  have hpr : p ≠ r := ordinary_not_regular hr (pair_reverse f.pq.symm ho')
  have hf : Face S (flip A q) p r q := ⟨ht,hp,hrq,flip_side f.third,hpr,f.qr,hr.pr.symm⟩
  have hh : ∃ t ∈ S, t ∉ line p r ∧ (t ∈ flip A q ↔ t ∈ flip A x) := by
    by_contra h
    have hu : S ⊆ pointsOn S (line p r) ∪ {q,x} := by
      intro t ht
      by_cases hm : t ∈ line p r
      · exact mem_union_left _ (mem_pointsOn.mpr ⟨ht,hm⟩)
      apply mem_union_right
      by_contra hn'
      rw [mem_insert,mem_singleton,not_or] at hn'
      exact h ⟨t,ht,hm,(mem_flip hn'.1).trans (mem_flip hn'.2).symm⟩
    have := (card_le_card hu).trans (card_union_le _ _)
    have := line_le_max (show 2 ≤ S.card by omega) (l:=line p r) ⟨p,r,hpr,rfl⟩
    have : ({q,x} : Finset Point).card ≤ 2 := card_le_two
    omega
  have he := same_ray ht ht' hp hrq hp' hrx hpr hh hr.p_mem (hf.outside hs)
  rw [mem_flip_self,mem_flip f.pr.symm] at he
  tauto

theorem Face.no_second (f : Face S A x p q) (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ho : pointsOn S (line p q) = {p,q}) (hi : flip A q ∈ interiorCorners S p q)
    (ho' : pointsOn S (line p x) = {p,x}) : ¬ Tri S (flip A x) := by
  obtain ⟨⟨a,ha,_,_,hq⟩,_,_⟩ := interior_wing hs hn f.qr ho hi
  have hf : Face S (flip (flip A q) q) x p q := by rwa [flip_flip]
  have hu := named_turn hs ha.cycle.swap hf hq
  exact f.double_ordinary hs hn ho ho' hu.swap_last.card (mem_filter.mp (mem_filter.mp hi).1).2.1

end Orchard.Dual

#print axioms Orchard.Dual.Face.double_ordinary
#print axioms Orchard.Dual.Face.no_second
