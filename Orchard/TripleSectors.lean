import Orchard.RegularSectors

/-!
# An eight-sector bound for the base requests at a triple vertex

Count the requests missing one support. Every such request uses a
nontriangle missing one of the other two supports. Across a named
side the nontriangle determines the original request. Together with
the other two types of requests this uses at most eight sectors.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x r : Point} {l : Set Point}

theorem regular_shift (hr : Regular S p x r) (ht : Tri S A)
    (hp : p ∈ sides S A) (hx : x ∈ sides S A) :
    flip A p ∈ regularSectors S x (line p x) := by
  have he := line_unique (l := line p x) ⟨p,x,hr.pq,rfl⟩ (left_mem_line _ _)
    (show r ∈ line p x from hr.col) hr.pr
  have hv := (ht.touches hp hx hr.pq).flip (left_mem_line _ _)
  rw [he] at hv ⊢
  exact regular_sector hr.swap_last (flip_chamber hp) (flip_side hp) (ht.rotate hp hx hr) hv

theorem sector_exchange (hr : Regular S p x r) (he : line p x = l)
    (ha : A ∈ tripleBase S r l) (hn : ¬ Tri S (flip A p)) :
    flip A p ∈ regularSectors S x l \ tripleBase S x l := by
  subst l
  obtain ⟨_,_,h⟩ := mem_filter.mp (tripleBase_sector ha)
  have ht := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.1
  refine mem_sdiff.mpr ⟨regular_shift hr ht
    (h _ (mem_pointsOn.mpr ⟨hr.p_mem,left_mem_line _ _⟩) hr.pr)
    (h _ (mem_pointsOn.mpr ⟨hr.q_mem,right_mem_line _ _⟩) hr.qr),?_⟩
  intro h
  exact hn (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.1

theorem sector_room (hs : Spans S) (hr : Regular S p x r) (he : line p x = l) :
    ((tripleBase S r l).filter fun A => ¬ Tri S (flip A p)).card + (tripleBase S x l).card ≤ 4 := by
  let T := (tripleBase S r l).filter fun A => ¬ Tri S (flip A p)
  have hc : T.card ≤ (regularSectors S x l \ tripleBase S x l).card := by
    apply card_le_card_of_injOn (fun A => flip A p)
    · exact fun _ h => sector_exchange hr he (mem_filter.mp h).1 (mem_filter.mp h).2
    intro A _ B _ h
    simpa only [flip_flip] using congrArg (fun C => flip C p) h
  have hh : (regularSectors S x l \ tripleBase S x l).card + (tripleBase S x l).card =
      (regularSectors S x l).card := card_sdiff_add_card_eq_card (fun _ h => tripleBase_sector h)
  subst l
  have ht : line p x ∈ tripleLines S := mem_tripleLines.mpr ⟨⟨p,x,hr.pq,rfl⟩,hr.card⟩
  exact le_trans (Nat.add_le_add_right hc _) (hh.le.trans
    (regularSectors_le hs ht (mem_pointsOn.mpr ⟨hr.q_mem,right_mem_line _ _⟩)))

theorem base_eight (hs : Spans S) (hl : l ∈ tripleLines S) :
    (∑ r ∈ pointsOn S l, (tripleBase S r l).card) ≤ 8 := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (pointsOn S l).card by
    rw [(mem_tripleLines.mp hl).2]; decide)
  obtain ⟨p,x,ht,rfl⟩ := named_triple hl hr
  have he := line_unique (l := line p x) ⟨p,x,ht.pq,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) ht.pq.symm
  have hp := sector_room hs ht rfl
  have hx := sector_room hs ht.swap he.symm
  let U := tripleBase S r (line p x)
  let P := U.filter fun A => ¬ Tri S (flip A p)
  let X := U.filter fun A => ¬ Tri S (flip A x)
  have hu : U ⊆ P ∪ X := by
    intro A ha
    obtain ⟨_,_,t,hm,htl,hn,hn'⟩ := mem_filter.mp ha
    rcases (ht.mem_iff (sides_subset _ _ hm)).mp htl with rfl|rfl|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hn'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hn'⟩)
    · exact (hn h).elim
  have hc := (card_le_card hu).trans (card_union_le _ _)
  have hz : pointsOn S (line p x) = {p,x,r} := by
    ext t
    rw [mem_pointsOn,mem_insert,mem_insert,mem_singleton]
    constructor
    · exact fun h => (ht.mem_iff h.1).mp h.2
    rintro (rfl|rfl|rfl)
    exacts [⟨ht.p_mem,left_mem_line _ _⟩,⟨ht.q_mem,right_mem_line _ _⟩,⟨ht.r_mem,ht.col⟩]
  rw [hz,sum_insert (by simp [ht.pq,ht.pr]),sum_pair ht.qr]
  change P.card + _ ≤ _ at hp
  change X.card + _ ≤ _ at hx
  change _ + (_ + U.card) ≤ _
  omega

end Orchard.Dual

#print axioms Orchard.Dual.regular_shift
#print axioms Orchard.Dual.sector_room
#print axioms Orchard.Dual.base_eight
