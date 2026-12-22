import Orchard.DoubleOrdinary

/-!
# Regular vertices across quadrilateral gaps

The triangular sector across the gap needs only a regular vertex
at its far endpoint. No condition is placed on the face across its
base. The two turns about that regular vertex recover a common
support for the two outer triangles.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S D A : Finset Point} {p q x y r a s z : Point}

def hotRegular (S : Finset Point) :=
  (sideDemand S).filter fun A => ∃ x p q, Face S A x p q ∧ Good S (flip A x) ∧
    ¬ Tri S (flip A p) ∧ (sides S (flip A p)).card ≤ 4 ∧
    pointsOn S (line p q) = {p,q} ∧ flip A q ∈ interiorCorners S p q ∧
    ∃ y, Face S (oppositeSector A p q) y q p ∧ (pointsOn S (line q y)).card = 3

structure RegularRim (S D : Finset Point) (p q x : Point) : Prop where
  side : Face S (flip D p) x p q
  exit : Good S (flip (flip D p) x)
  ordinary : pointsOn S (line p q) = {p,q}
  middle : oppositeSector D p q ∈ interiorCorners S p q
  across : ∃ y, Face S (flip D q) y q p ∧ (pointsOn S (line q y)).card = 3

theorem regular_rim_data (ha : A ∈ hotRegular S) :
    ∃ x p q, RegularRim S (flip A p) p q x ∧ ¬ Tri S (flip A p) ∧
      (sides S (flip A p)).card ≤ 4 ∧ ¬ Good S A := by
  obtain ⟨ha,x,p,q,hf,hg,hn,hc,ho,hi,he⟩ := mem_filter.mp ha
  have hm := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hbad : ¬ Good S A := (mem_filter.mp (mem_filter.mp hm).1).2
  refine ⟨x,p,q,⟨?_,?_,ho,?_,he⟩,hn,hc,hbad⟩
  · rwa [flip_flip]
  · rwa [flip_flip]
  · rwa [oppositeSector,flip_flip]

namespace RegularRim

variable (h : RegularRim S D p q x)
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

theorem common (k : RegularRim S D r s x) (hr : Regular S x p r)
    (hd : (sides S D).card ≤ 4)
    (hy : Face S (flip D q) y q p) (ho : p ∉ line x y)
    (hz : Face S (flip D s) z s r) (hne : x ≠ y) : y = z := by
  obtain ⟨u,hu,hc⟩ := h.across
  have he := hy.tri.unique hy.second hy.third hy.qr hy.first hy.pq hy.pr hu.first hu.pq hu.pr
  subst u
  obtain ⟨t,ht⟩ := Regular.third (sides_subset _ _ hy.second) (sides_subset _ _ hy.first)
    hy.pq.symm hc
  have ht' : t ∈ sides S D := by
    simpa only [flip_flip] using hy.tri.rotate hy.second hy.first ht
  have hty : y ∈ sides S (flip D t) := by
    simpa only [flip_flip] using (hy.tri.across_pair hy.first hy.second ht.swap).2
  have htp := (ordinary_not_regular ht.swap (pair_reverse h.side.qr h.ordinary)).symm
  have htr : t ≠ r := by
    rintro rfl
    rcases k.side.cases hty with he|he|he
    · exact hne he.symm
    · exact ht.qr he
    · subst y
      exact ordinary_not_regular ht.swap_last k.ordinary rfl
  have hqs : q ≠ s := by
    intro he
    have hr' : r ∈ sides S (flip D s) := hz.third
    rw [← he] at hr'
    rcases hy.cases hr' with h'|h'|h'
    · apply ho
      rw [← h']
      exact hr.swap_last.col
    · exact k.side.qr (h'.trans he)
    · exact hr.qr h'.symm
  have hps : p ≠ s := (ordinary_not_regular hr.swap_last k.ordinary).symm
  have hrq : q ≠ r := ordinary_not_regular hr h.ordinary
  have hm : ({p,q,r,s} : Finset Point) ⊆ sides S D :=
    insert_subset h.first (insert_subset h.second (insert_subset k.first
      (singleton_subset_iff.mpr k.second)))
  have heq : ({p,q,r,s} : Finset Point) = sides S D := by
    apply eq_of_subset_of_card_le hm
    simpa [h.side.qr,hr.qr,hps,hrq,hqs,k.side.qr] using hd
  rw [← heq,mem_insert,mem_insert,mem_insert,mem_singleton] at ht'
  have hts := ((ht'.resolve_left htp).resolve_left ht.pr.symm).resolve_left htr
  subst t
  rcases hz.cases hty with h'|h'|h'
  · exact h'
  · exact (ht.qr h').elim
  · apply False.elim
    apply ho
    rw [h']
    exact hr.swap_last.col

end RegularRim
end Orchard.Dual

#print axioms Orchard.Dual.regular_rim_data
#print axioms Orchard.Dual.RegularRim.common
