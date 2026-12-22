import Orchard.SideCredit

/-!
# Ordinary corners of quadrilateral gaps

Two triangular sectors meet the two sides of the gap at
an ordinary crossing. The triangular sector between them has a
triangle across its base. This gives two named supports of that outer
triangle. The second sector either has an exit or uses another
ordinary crossing with a triangular neighbour.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S D A : Finset Point} {p q x y r a : Point}

def PayingSide (S C : Finset Point) (q p : Point) : Prop :=
  (forward S C 0).Nonempty ∨
    ∃ y, Face S C y q p ∧ pointsOn S (line q y) = {q,y} ∧ Tri S (flip C y)

def hotSide (S : Finset Point) :=
  (sideDemand S).filter fun A => ∃ x p q, Face S A x p q ∧ Good S (flip A x) ∧
    ¬ Tri S (flip A p) ∧ (sides S (flip A p)).card ≤ 4 ∧
    pointsOn S (line p q) = {p,q} ∧ flip A q ∈ interiorCorners S p q ∧
    PayingSide S (oppositeSector A p q) q p

structure RimAt (S D : Finset Point) (p q x : Point) : Prop where
  side : Face S (flip D p) x p q
  exit : Good S (flip (flip D p) x)
  ordinary : pointsOn S (line p q) = {p,q}
  middle : oppositeSector D p q ∈ interiorCorners S p q
  across : PayingSide S (flip D q) q p

theorem ordinary_not_regular (hr : Regular S x p r) (ho : pointsOn S (line p q) = {p,q}) :
    q ≠ r := by
  rintro rfl
  have hh := hr.swap.swap_last.card
  rw [ho,show ({p,q} : Finset Point).card = 2 by simp [hr.qr]] at hh
  omega

theorem corner_exit (hf : Face S A x p q) (ho : pointsOn S (line p q) = {p,q})
    (he : (forward S A 0).Nonempty) : Good S (flip A x) := by
  obtain ⟨z,hz⟩ := he
  have hg := good_of_forward hz
  rcases hf.cases (mem_filter.mp hz).1 with h|h|h
  · rwa [← h]
  · subst z
    have hh := hf.tri.adjacent_regular hf.second hf.third hf.qr hg
    rw [ho,show ({p,q} : Finset Point).card = 2 by simp [hf.qr]] at hh
    omega
  · subst z
    have hh := hf.tri.adjacent_regular hf.third hf.second hf.qr.symm hg
    rw [pair_reverse hf.qr ho,show ({q,p} : Finset Point).card = 2 by simp [hf.qr.symm]] at hh
    omega

theorem rim_data (ha : A ∈ hotSide S) :
    ∃ x p q, RimAt S (flip A p) p q x ∧ ¬ Tri S (flip A p) ∧
      (sides S (flip A p)).card ≤ 4 ∧ ¬ Good S A := by
  obtain ⟨ha,x,p,q,hf,hg,hn,hc,ho,hi,he⟩ := mem_filter.mp ha
  have hm := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hbad : ¬ Good S A := (mem_filter.mp (mem_filter.mp hm).1).2
  refine ⟨x,p,q,⟨?_,?_,ho,?_,he⟩,hn,hc,hbad⟩
  · rwa [flip_flip]
  · rwa [flip_flip]
  · rwa [oppositeSector,flip_flip]

namespace RimAt

variable (h : RimAt S D p q x)
include h

theorem first : p ∈ sides S D := by
  simpa only [flip_flip] using flip_side h.side.second

theorem second : q ∈ sides S D := by
  have hf := h.side
  simpa only [flip_flip] using hf.tri.ordinary_side hf.second hf.third hf.qr h.ordinary

theorem regular : ∃ r, Regular S x p r :=
  Regular.third (sides_subset _ _ h.side.first) (sides_subset _ _ h.side.second)
    h.side.pq (h.side.tri.adjacent_regular h.side.first h.side.second h.side.pq h.exit)

theorem next_side (hr : Regular S x p r) : r ∈ sides S D := by
  simpa only [flip_flip] using h.side.tri.rotate h.side.second h.side.first hr.swap

theorem outer (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ∃ a y, Face S (oppositeSector D p q) p q a ∧
      Face S (flip (oppositeSector D p q) a) a x y ∧
      Face S (flip D q) y q p ∧ p ∉ line x y := by
  obtain ⟨hw,hb,_⟩ := interior_wing hs hn h.side.qr h.ordinary h.middle
  obtain ⟨a,b,c,ha,hu,hb',hc,hbp,hbq,hcp,hcq,hl⟩ := hw.sides hs
  rw [oppositeSector,flip_flip] at hc
  rw [oppositeSector,flip_comm _ q p,flip_flip] at hb' hb
  have he := h.side.tri.unique h.side.second h.side.third h.side.qr hc hcp hcq
    h.side.first h.side.pq h.side.pr
  subst c
  obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp hb
  refine ⟨a,b,ha,hu.swap,⟨ht,hb',hq,hp,hbq,hbp,ha.pq.symm⟩,?_⟩
  rwa [← line_unique (l := line b x) ⟨b,x,hu.qr,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hu.qr.symm]

theorem away (hr : Regular S x p r) (ha : Face S (oppositeSector D p q) p q a) : r ≠ a := by
  obtain ⟨t,ht⟩ := Regular.third (sides_subset _ _ h.side.first) (sides_subset _ _ h.side.third)
    h.side.pr (h.side.tri.adjacent_regular h.side.first h.side.third h.side.pr h.exit)
  have ht' : t ∈ sides S (oppositeSector D p q) :=
    h.side.tri.rotate h.side.third h.side.first ht.swap
  have htp : t ≠ p :=
    (ordinary_not_regular ht (pair_reverse h.side.qr h.ordinary)).symm
  have he := ha.tri.unique ha.first ha.second ha.pq ht' htp ht.qr.symm
    ha.third ha.pr.symm ha.qr.symm
  subst t
  intro hh
  subst a
  exact h.side.qr (hr.swap_last.unique ht.swap_last)

theorem other_corner (hy : Face S (flip D q) y q p) :
    (∃ t, Regular S y q t) ∨
      (pointsOn S (line q y) = {q,y} ∧ Tri S (flip (flip D q) y)) := by
  rcases h.across with he|⟨z,hz,ho,ht⟩
  · left
    have hg := corner_exit hy (pair_reverse h.side.qr h.ordinary) he
    exact Regular.third (sides_subset _ _ hy.first) (sides_subset _ _ hy.second)
      hy.pq (hy.tri.adjacent_regular hy.first hy.second hy.pq hg)
  · have he := hy.tri.unique hy.second hy.third hy.qr hy.first hy.pq hy.pr hz.first hz.pq hz.pr
    subst z
    exact Or.inr ⟨ho,ht⟩

end RimAt
end Orchard.Dual

#print axioms Orchard.Dual.rim_data
#print axioms Orchard.Dual.RimAt.outer
#print axioms Orchard.Dual.RimAt.away
