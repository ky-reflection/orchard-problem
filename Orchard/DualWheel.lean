import Orchard.DualFrontier
import Orchard.StripSystem

/-!
# Opposite exterior triangles at an ordinary vertex

If the opposite triangles at a crossing both have a triangular
neighbour across their base, and both ends of both bases are
regular, the two outer faces must share a vertex. Their signs
show that they use different rays there. Consequently all but
four supports pass through that vertex.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular line_le_max)

variable {S A B : Finset Point} {p q a b c d : Point}

theorem line_slack (hv : Violates S) (hn : 8 ≤ S.card) :
    maxLine S + 4 < S.card := by
  have h := hv.maxLine_cap (by omega)
  by_contra he
  have hm := Int.mul_nonneg (show 0 ≤ (maxLine S : ℤ) by omega)
    (show 0 ≤ (maxLine S : ℤ)-4 by omega)
  linarith

theorem same_ray (ha : Tri S A) (hb : Tri S B) (hab : b ∈ sides S A)
    (hac : c ∈ sides S A) (hbb : b ∈ sides S B) (hbc : c ∈ sides S B)
    (h : b ≠ c) (ht : ∃ t ∈ S, t ∉ line b c ∧ (t ∈ A ↔ t ∈ B))
    (hp : p ∈ S) (hl : p ∉ line b c) : p ∈ A ↔ p ∈ B := by
  obtain ⟨t,ht,ht',he⟩ := ht
  have ht₁ : val t (cross b c) ≠ 0 := mt cross_zero.mp ht'
  have ht₂ : val t (opposite (cross b c)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
  have hp₁ : val p (cross b c) ≠ 0 := mt cross_zero.mp hl
  have hp₂ : val p (opposite (cross b c)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
  rcases ha.vertex hab hac h with hA|hA <;> rcases hb.vertex hbb hbc h with hB|hB
  · exact (hA.sign hp hp₁).trans (hB.sign hp hp₁).symm
  · rw [hA.sign ht ht₁,hB.sign ht ht₂,val_opposite,neg_pos] at he
    rcases lt_or_gt_of_ne ht₁ with h|h
    · exact (h.not_gt (he.mpr h)).elim
    · exact (h.not_gt (he.mp h)).elim
  · rw [hA.sign ht ht₂,hB.sign ht ht₁,val_opposite,neg_pos] at he
    rcases lt_or_gt_of_ne ht₁ with h|h
    · exact (h.not_gt (he.mp h)).elim
    · exact (h.not_gt (he.mpr h)).elim
  · exact (hA.sign hp hp₂).trans (hB.sign hp hp₂).symm

def oppositeSector (A : Finset Point) (p q : Point) := flip (flip A p) q

theorem opposite_involutive (A : Finset Point) (p q : Point) :
    oppositeSector (oppositeSector A p q) p q = A := by
  unfold oppositeSector
  rw [flip_comm _ q p,flip_flip,flip_flip]

private theorem four_changes (hn : maxLine S + 4 < S.card)
    (ha : Face S (flip A a) a b c)
    (hd : Face S (flip (oppositeSector A p q) d) d c b)
    (hp : p ∈ S) (hpq : p ≠ q) (hpa : p ≠ a) (hpd : p ≠ d)
    (hl : p ∉ line b c) : False := by
  have ht : ∃ t ∈ S, t ∉ line b c ∧
      (t ∈ flip A a ↔ t ∈ flip (oppositeSector A p q) d) := by
    by_contra! he
    have hs : S ⊆ pointsOn S (line b c) ∪ {p,q,a,d} := by
      intro t ht
      by_cases hl : t ∈ line b c
      · exact mem_union_left _ (mem_pointsOn.mpr ⟨ht,hl⟩)
      apply mem_union_right
      by_contra hh
      simp only [mem_insert,mem_singleton,not_or] at hh
      have hp' := he t ht hl
      simp only [oppositeSector,mem_flip hh.2.2.1,mem_flip hh.2.2.2,mem_flip hh.2.1,
        mem_flip hh.1] at hp'
      tauto
    have hc := (card_le_card hs).trans (card_union_le _ _)
    have hm := line_le_max (show 2 ≤ S.card by omega) (l := line b c) ⟨b,c,ha.qr,rfl⟩
    have hh : ({p,q,a,d} : Finset Point).card ≤ 4 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))))
    omega
  have he := same_ray ha.tri hd.tri ha.second ha.third hd.third hd.second ha.qr ht hp hl
  simp only [oppositeSector,mem_flip hpa,mem_flip hpd,mem_flip hpq,mem_flip_self] at he
  tauto


def Wing (S A : Finset Point) (p q : Point) : Prop :=
  ∃ a, Face S A p q a ∧ Tri S (flip A a) ∧
    (pointsOn S (line a p)).card = 3 ∧ (pointsOn S (line a q)).card = 3

theorem Wing.sides (hw : Wing S A p q) (hs : Spans S) :
    ∃ a b c, Face S A p q a ∧ Face S (flip A a) a b c ∧
      b ∈ sides S (flip A p) ∧ c ∈ sides S (flip A q) ∧
      b ≠ p ∧ b ≠ q ∧ c ≠ p ∧ c ≠ q ∧ p ∉ line b c := by
  obtain ⟨a,h,ht,hp,hq⟩ := hw
  obtain ⟨b,hb⟩ := Regular.third (sides_subset _ _ h.third) (sides_subset _ _ h.first)
    h.pr.symm hp
  obtain ⟨c,hc⟩ := Regular.third (sides_subset _ _ h.third) (sides_subset _ _ h.second)
    h.qr.symm hq
  have hout := h.cycle.cycle.turn hs ht hb hc
  refine ⟨a,b,c,h,hout,h.tri.rotate h.first h.third hb.swap,
    h.tri.rotate h.second h.third hc.swap,hb.qr.symm,?_,?_,hc.qr.symm,?_⟩
  · rintro rfl
    exact h.cycle.cycle.outside hs hb.col
  · rintro rfl
    exact h.swap.cycle.outside hs hc.col
  · intro he
    exact hout.cycle.outside hs (hb.swap.swap_last.through
      (l := line b c) ⟨b,c,hout.qr,rfl⟩ he (left_mem_line _ _)).2

theorem opposite_wings (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hw : Wing S A p q) (hw' : Wing S (oppositeSector A p q) p q)
    (hB : flip A p ∈ corners S p q) (hC : flip A q ∈ corners S p q) : False := by
  obtain ⟨a,b,c,hA,hU,hb,hc,hbp,hbq,hcp,hcq,hl⟩ := hw.sides hs
  obtain ⟨d,x,y,hD,hV,hx,hy,hxp,hxq,hyp,hyq,_⟩ := hw'.sides hs
  obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp hB
  obtain ⟨_,ht',hp',hq'⟩ := mem_filter.mp hC
  rw [oppositeSector,flip_flip] at hy
  rw [oppositeSector,flip_comm _ q p,flip_flip] at hx
  have hyb := ht.unique hp hq hA.pq hy hyp hyq hb hbp hbq
  have hxc := ht'.unique hp' hq' hA.pq hx hxp hxq hc hcp hcq
  subst x y
  exact four_changes hn hU hV (sides_subset _ _ hA.first) hA.pq hA.pr hD.pr hl

end Orchard.Dual

#print axioms Orchard.Dual.line_slack
#print axioms Orchard.Dual.opposite_wings
