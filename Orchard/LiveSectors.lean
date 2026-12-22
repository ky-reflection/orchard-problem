import Orchard.TripleSectors

/-!
# A regular vertex with a good sector

If there is a good triangle at the vertex, each choice of missing
support loses two possible base requests. The excluded sectors are
a good triangle or one of its neighbours and the corresponding
antipode. If there is no good triangle, all three directions are
frozen and there is no side request.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x r : Point} {l : Set Point}

def LiveVertex (S : Finset Point) (l : Set Point) : Prop :=
  ∃ A p, Good S A ∧ p ∈ sides S A ∧ p ∈ l ∧ Touches S A l

def NearGood (S A : Finset Point) (l : Set Point) : Prop :=
  Good S A ∨ ∃ p ∈ sides S A, p ∈ l ∧ Good S (flip A p)

theorem LiveVertex.names (hv : LiveVertex S l) (hl : l ∈ tripleLines S) :
    ∃ A p x r, Good S A ∧ p ∈ sides S A ∧ x ∈ sides S A ∧
      Regular S p x r ∧ line p x = l := by
  obtain ⟨A,p,hg,hp,hm,v,hw,hz⟩ := hv
  obtain ⟨hi,hc⟩ := mem_tripleLines.mp hl
  have mp : p ∈ pointsOn S l := mem_pointsOn.mpr ⟨sides_subset _ _ hp,hm⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by
    rw [card_erase_of_mem mp,hc]; decide)
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨hq,hm'⟩ := mem_pointsOn.mp hq
  obtain ⟨x,hx,hxp,hv⟩ := second_side hg.1.1 hw ((hz p).mpr hm) ((hz q).mpr hm') hne hq
  obtain ⟨r,hr⟩ := Regular.third (sides_subset _ _ hp) (sides_subset _ _ hx)
    hxp.symm (hg.2 _ hp _ hx hxp.symm)
  exact ⟨A,p,x,r,hg,hp,hx,hr,(line_unique hi hm ((hz x).mp hv) hr.pq).symm⟩

theorem near_shift (hr : Regular S p x r) (hg : Good S A)
    (hp : p ∈ sides S A) (hx : x ∈ sides S A) :
    ∃ B ∈ regularSectors S x (line p x), NearGood S B (line p x) := by
  refine ⟨flip A p,regular_shift hr hg.1 hp hx,.inr ⟨p,flip_side hp,left_mem_line _ _,?_⟩⟩
  rwa [flip_flip]

theorem LiveVertex.sector (hv : LiveVertex S l) (hl : l ∈ tripleLines S)
    (hr : r ∈ pointsOn S l) : ∃ A ∈ regularSectors S r l, NearGood S A l := by
  obtain ⟨A,p,x,t,hg,hp,hx,ht,rfl⟩ := hv.names hl
  obtain ⟨hr,hm⟩ := mem_pointsOn.mp hr
  rcases (ht.mem_iff hr).mp hm with h|h|h
  · subst r
    have he := line_unique (l := line p x) ⟨p,x,ht.pq,rfl⟩
      (right_mem_line _ _) (left_mem_line _ _) ht.pq.symm
    rw [he]
    exact near_shift ht.swap hg hx hp
  · subst r
    exact near_shift ht hg hp hx
  · subst r
    exact ⟨A,regular_sector ht hg.1.1 hp hx (hg.1.touches hp hx ht.pq),.inl hg⟩

theorem NearGood.antipode (h : NearGood S A l) (ha : A ∈ chambers S) :
    NearGood S (S \ A) l := by
  rcases h with hg|⟨p,hp,hm,hg⟩
  · exact .inl hg.antipode
  · refine .inr ⟨p,antipode_side ha hp,hm,?_⟩
    rw [antipode_flip _ (sides_subset _ _ hp)]
    exact hg.antipode

theorem NearGood.excludes (h : NearGood S A l) (r : Point) : A ∉ tripleBase S r l := by
  intro ha
  obtain ⟨hm,hn,_⟩ := mem_filter.mp ha
  rcases h with hg|⟨p,hp,hl,hg⟩
  · exact hn hg
  · exact (mem_filter.mp hm).2 _ hp hl hg

theorem LiveVertex.base_two (hv : LiveVertex S l) (hs : Spans S) (hl : l ∈ tripleLines S)
    (hr : r ∈ pointsOn S l) : (tripleBase S r l).card ≤ 2 := by
  obtain ⟨A,ha,hn⟩ := hv.sector hl hr
  obtain ⟨hm,ht,hA⟩ := mem_filter.mp ha
  have ha' : S \ A ∈ regularSectors S r l := mem_filter.mpr
    ⟨antipode_chamber hm,ht.antipode,fun _ h h' => antipode_side hm (hA _ h h')⟩
  have hne : A ≠ S \ A := by
    intro he
    have hh : r ∈ A ↔ r ∈ S \ A := he ▸ Iff.rfl
    rw [mem_sdiff] at hh
    have := (mem_pointsOn.mp hr).1
    tauto
  have hu : ({A,S \ A} : Finset (Finset Point)) ⊆ regularSectors S r l \ tripleBase S r l :=
    insert_subset (mem_sdiff.mpr ⟨ha,hn.excludes r⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ha',(hn.antipode hm).excludes r⟩))
  have hc := card_le_card hu
  rw [card_pair hne] at hc
  have hh : (regularSectors S r l \ tripleBase S r l).card + (tripleBase S r l).card =
      (regularSectors S r l).card := card_sdiff_add_card_eq_card (fun _ h => tripleBase_sector h)
  have := regularSectors_le hs hl hr
  omega

theorem live_of_side (ha : A ∈ sideFees S r l) : LiveVertex S l := by
  obtain ⟨hm,_,hg,_⟩ := mem_filter.mp ha
  obtain ⟨_,ht,hp,x,hx,hrx,rfl⟩ := mem_filter.mp hm
  exact ⟨flip A r,r,hg,flip_side hp,left_mem_line _ _,
    (ht.touches hp hx hrx).flip (left_mem_line _ _)⟩

theorem frozen_of_dead (hv : ¬ LiveVertex S l) (hr : r ∈ pointsOn S l) : Frozen S r l :=
  fun A _ hm ht hg _ => hv ⟨A,r,hg,hm,(mem_pointsOn.mp hr).2,ht⟩

end Orchard.Dual

#print axioms Orchard.Dual.LiveVertex.base_two
#print axioms Orchard.Dual.live_of_side
#print axioms Orchard.Dual.frozen_of_dead
