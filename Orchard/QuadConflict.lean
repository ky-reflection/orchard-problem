import Orchard.QuadBridge

/-!
# Incompatible extensions at opposite ordinary corners of a quadrilateral

The outer triangles use the same two supports. Their signs on p
differ, so they take opposite rays at the common vertex. The sign
sets differ in at most six entries. Hence all but six originals would
be collinear, contradicting the line cap.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular line_le_max)

variable {S D : Finset Point} {p q r s x : Point}

theorem six_slack (hv : Violates S) (hn : 12 ≤ S.card) :
    maxLine S + 6 < S.card := by
  have h := hv.maxLine_cap (by omega)
  by_contra he
  have hm := Int.mul_nonneg (show 0 ≤ (maxLine S : ℤ) by omega)
    (show 0 ≤ (maxLine S : ℤ)-6 by omega)
  linarith

theorem RimAt.conflict (h : RimAt S D p q x) (k : RimAt S D r s x)
    (hs : Spans S) (hn : maxLine S + 6 < S.card)
    (hr : Regular S x p r) (hd : (sides S D).card ≤ 4) : False := by
  obtain ⟨a,y,ha,hu,hy,ho⟩ := h.outer hs (by omega)
  obtain ⟨b,z,hb,hv,hz,ho'⟩ := k.outer hs (by omega)
  obtain ⟨w,hw,hw',hxw,hpw⟩ : ∃ w, w ∈ sides S (flip (oppositeSector D p q) a) ∧
      w ∈ sides S (flip (oppositeSector D r s) b) ∧ x ≠ w ∧ p ∉ line x w := by
    rcases h.joint_support k hs (by omega) hr hd ha hb hy ho hz ho' with h|⟨h,hp⟩
    · subst z
      exact ⟨y,hu.third,hv.third,hu.qr,ho⟩
    · subst b
      exact ⟨a,hu.first,hv.first,hu.pq.symm,hp⟩
  have hps := (ordinary_not_regular hr.swap_last k.ordinary).symm
  have hpb := k.away hr.swap_last hb
  have ht : ∃ t ∈ S, t ∉ line x w ∧
      (t ∈ flip (oppositeSector D p q) a ↔ t ∈ flip (oppositeSector D r s) b) := by
    by_contra! hh
    have hs' : S ⊆ pointsOn S (line x w) ∪ {p,q,r,s,a,b} := by
      intro t ht
      by_cases hm : t ∈ line x w
      · exact mem_union_left _ (mem_pointsOn.mpr ⟨ht,hm⟩)
      apply mem_union_right
      by_contra he'
      simp only [mem_insert,mem_singleton,not_or] at he'
      obtain ⟨tp,tq,tr,ts,ta,tb⟩ := he'
      have hh' := hh _ ht hm
      simp only [oppositeSector,mem_flip tp,mem_flip tq,mem_flip tr,
        mem_flip ts,mem_flip ta,mem_flip tb] at hh'
      tauto
    have hb := (card_le_card hs').trans (card_union_le _ _)
    have hm := line_le_max (show 2 ≤ S.card by omega) (l := line x w) ⟨x,w,hxw,rfl⟩
    have hc : ({p,q,r,s,a,b} : Finset Point).card ≤ 6 := by
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      exact Nat.succ_le_succ card_le_two
    omega
  have he := same_ray hu.tri hv.tri hu.second hw hv.second hw' hxw ht hr.q_mem hpw
  simp only [oppositeSector,mem_flip ha.pr,mem_flip hpb,mem_flip ha.pq,
    mem_flip hr.qr,mem_flip hps,mem_flip_self] at he
  tauto

end Orchard.Dual

#print axioms Orchard.Dual.six_slack
#print axioms Orchard.Dual.RimAt.conflict
