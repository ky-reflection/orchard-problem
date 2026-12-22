import Orchard.QuadDiagonal

/-!
# A second ordinary corner on the far side

If the fourth vertex of the quadrilateral is ordinary, the two
triangles along its sides have a common triangular neighbour across
that vertex. The middle bases on the original two paths must then
coincide. This gives the second common support of the outer triangles.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A D : Finset Point} {p q r s a b x y : Point}

theorem named_turn (hs : Spans S) (ha : Face S A p q a)
    (hy : Face S (flip A p) y q p) (hc : (pointsOn S (line a p)).card = 3) :
    Regular S p a y := by
  obtain ⟨t,ht⟩ := Regular.third (sides_subset _ _ ha.third) (sides_subset _ _ ha.first)
    ha.pr.symm hc
  have ht' := ha.tri.rotate ha.first ha.third ht.swap
  have htq : t ≠ q := by
    rintro rfl
    exact ha.cycle.cycle.outside hs ht.col
  have he := hy.tri.unique hy.second hy.third hy.qr ht' htq ht.qr.symm
    hy.first hy.pq hy.pr
  subst t
  exact ht.swap

namespace RimAt

variable (h : RimAt S D p q x)
include h

theorem turns (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ha : Face S (oppositeSector D p q) p q a) (hy : Face S (flip D q) y q p) :
    Regular S p a y ∧ Regular S q a x := by
  obtain ⟨⟨t,hf,_,hp,hq⟩,_,_⟩ := interior_wing hs hn h.side.qr h.ordinary h.middle
  have he := ha.tri.unique ha.first ha.second ha.pq hf.third hf.pr.symm hf.qr.symm
    ha.third ha.pr.symm ha.qr.symm
  subst t
  constructor
  · apply named_turn hs ha _ hp
    rw [oppositeSector,flip_comm _ q p,flip_flip]
    exact hy
  · apply named_turn hs ha.cycle.swap _ hq
    rw [oppositeSector,flip_flip]
    exact h.side

theorem far_turn (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ha : Face S (oppositeSector D p q) p q a) (hy : Face S (flip D q) y q p) :
    a ∈ sides S (oppositeSector D q y) ∧ a ≠ y ∧ p ∉ line x a := by
  obtain ⟨hu,hv⟩ := h.turns hs hn ha hy
  refine ⟨hy.tri.rotate hy.first hy.third hu.swap_last.swap,hu.qr,?_⟩
  rw [← line_unique (l := line x q) ⟨x,q,h.side.pr,rfl⟩ (left_mem_line _ _)
    (show a ∈ line x q from hv.swap_last.swap.col) hv.qr.symm]
  exact h.side.swap.outside hs

theorem joint_support (k : RimAt S D r s x)
    (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hr : Regular S x p r) (hd : (sides S D).card ≤ 4)
    (ha : Face S (oppositeSector D p q) p q a) (hb : Face S (oppositeSector D r s) r s b)
    (hy : Face S (flip D q) y q p) (ho : p ∉ line x y)
    {z : Point} (hz : Face S (flip D s) z s r) (ho' : r ∉ line x z) :
    y = z ∨ (a = b ∧ p ∉ line x a) := by
  rcases h.common_outer k hr hd hy ho hz ho' with he|⟨he,he',_,ht⟩
  · exact .inl he
  subst y z
  obtain ⟨ha',has,hout⟩ := h.far_turn hs hn ha hy
  obtain ⟨hb',hbq,_⟩ := k.far_turn hs hn hb hz
  have hq : q ∈ sides S (oppositeSector D q s) := by
    rw [oppositeSector,flip_comm _ q s]
    exact flip_side hz.first
  have hₛ : s ∈ sides S (oppositeSector D q s) := flip_side hy.first
  rw [oppositeSector,flip_comm _ s q] at hb'
  exact .inr ⟨ht.unique hq hₛ hz.pq ha' ha.qr.symm has hb' hbq hb.qr.symm,hout⟩

end RimAt
end Orchard.Dual

#print axioms Orchard.Dual.RimAt.turns
#print axioms Orchard.Dual.RimAt.far_turn
#print axioms Orchard.Dual.RimAt.joint_support
