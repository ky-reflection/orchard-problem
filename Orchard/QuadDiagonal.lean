import Orchard.QuadRim
import Orchard.RegularSectors

/-!
# The opposite endpoint of a quadrilateral gap

Suppose the two triangular sectors along adjacent sides p and r
of a quadrilateral have regular outer vertices and ordinary inner
vertices. The other side q at the first ordinary vertex must meet
the other side s at the second one. A diagonal cannot give the
fourth corner. This follows from the side test on the triangle
across r and requires no polygon ordering axiom.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S D : Finset Point} {p q r s x y z t : Point}

namespace RimAt

variable (h : RimAt S D p q x) (k : RimAt S D r s x)
include h k

theorem diagonal (hr : Regular S x p r) (hy : Face S (flip D q) y q p)
    (ht : Regular S y q t) : t ≠ r := by
  intro he
  subst t
  have hv : Touches S D (line y q) := by
    simpa only [flip_flip] using
      (hy.tri.touches hy.first hy.second hy.pq).flip (right_mem_line _ _)
  obtain ⟨v,hv,hz⟩ := hv.flip (show r ∈ line y q from ht.col)
  obtain ⟨u,hu,hur,huz⟩ := second_side k.side.tri.1 hv ((hz r).mpr ht.col)
    ((hz q).mpr (right_mem_line _ _)) ht.qr ht.q_mem
  have hu' := (hz u).mp huz
  rcases k.side.cases hu with he|he|he
  · subst u
    have hx := line_unique (l := line y q) ⟨y,q,ht.pq,rfl⟩
      hu' (show r ∈ line y q from ht.col) hr.pr
    have hq : q ∈ line x r := hx ▸ right_mem_line y q
    rcases (hr.swap_last.mem_iff ht.q_mem).mp hq with hh|hh|hh
    exacts [h.side.pr hh.symm,ht.qr hh,h.side.qr hh.symm]
  · exact hur he
  · subst u
    have he := line_unique (l := line y q) ⟨y,q,ht.pq,rfl⟩
      (show r ∈ line y q from ht.col) hu' k.side.qr
    have hh := ht.card
    rw [he,k.ordinary,show ({r,s} : Finset Point).card = 2 by simp [k.side.qr]] at hh
    omega

theorem fourth_side (hr : Regular S x p r) (hd : (sides S D).card ≤ 4)
    (hy : Face S (flip D q) y q p) (ho : p ∉ line x y) :
    Regular S y q s ∨ (y = s ∧ pointsOn S (line q y) = {q,y} ∧ Tri S (flip (flip D q) y)) := by
  have hqs : q ≠ s := by
    intro he
    have hh : r ∈ sides S (flip D q) := by
      rw [he]
      have hk := (mem_filter.mp k.middle).1
      have hf := (mem_filter.mp hk).2
      simpa only [oppositeSector,flip_comm _ s r,flip_flip] using flip_side hf.2.1
    rcases hy.cases hh with h'|h'|h'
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
  have he : ({p,q,r,s} : Finset Point) = sides S D := by
    apply eq_of_subset_of_card_le hm
    simpa [h.side.qr,hr.qr,hps,hrq,hqs,k.side.qr] using hd
  have fourth (t : Point) (ht : t ∈ sides S D) (hp : t ≠ p) (hq : t ≠ q) (hr : t ≠ r) :
      t = s := by
    rw [← he,mem_insert,mem_insert,mem_insert,mem_singleton] at ht
    exact ((ht.resolve_left hp).resolve_left hq).resolve_left hr
  rcases h.other_corner hy with ⟨t,ht⟩|⟨hyq,ht⟩
  · have ht' : t ∈ sides S D := by
      simpa only [flip_flip] using hy.tri.rotate hy.second hy.first ht.swap
    have htp := (ordinary_not_regular ht (pair_reverse h.side.qr h.ordinary)).symm
    have htr := h.diagonal k hr hy ht
    have he' := fourth _ ht' htp ht.qr.symm htr
    left
    rwa [← he']
  · have hy' : y ∈ sides S D := by
      simpa only [flip_flip] using hy.tri.ordinary_side hy.second hy.first hy.pq.symm hyq
    have hyr : y ≠ r := by
      intro h
      subst y
      exact ho hr.swap_last.col
    exact .inr ⟨fourth _ hy' hy.pr hy.pq hyr,hyq,ht⟩

theorem common_outer (hr : Regular S x p r) (hd : (sides S D).card ≤ 4)
    (hy : Face S (flip D q) y q p) (ho : p ∉ line x y)
    (hz : Face S (flip D s) z s r) (ho' : r ∉ line x z) :
    y = z ∨ (y = s ∧ z = q ∧ pointsOn S (line q s) = {q,s} ∧
      Tri S (oppositeSector D q s)) := by
  have h₁ := h.fourth_side k hr hd hy ho
  have h₂ := k.fourth_side h hr.swap_last hd hz ho'
  rcases h₁ with h₁|⟨h₁,hq,hE⟩ <;> rcases h₂ with h₂|⟨h₂,hs,_⟩
  · exact .inl (h₁.swap.swap_last.unique h₂.swap_last.swap.swap_last)
  · subst z
    have ht := h₁.swap_last.swap.swap_last.card
    rw [hs,show ({s,q} : Finset Point).card = 2 by simp [h₁.qr.symm]] at ht
    omega
  · subst y
    have ht := h₂.swap_last.swap.swap_last.card
    rw [hq,show ({q,s} : Finset Point).card = 2 by simp [h₂.qr.symm]] at ht
    omega
  · subst y z
    exact .inr ⟨rfl,rfl,hq,hE⟩

end RimAt
end Orchard.Dual

#print axioms Orchard.Dual.RimAt.diagonal
#print axioms Orchard.Dual.RimAt.fourth_side
#print axioms Orchard.Dual.RimAt.common_outer
