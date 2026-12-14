import Orchard.DualSquare
import Orchard.DualRim

/-!
# Disjoint flanked triangles

A flanked sector can have only one ordinary corner. If it also
has an exit then the third neighbour is triangular, so it is
already in the surrounded class.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {l k : Set Point} {p q a : Point}

def guardedAt (S : Finset Point) (l : Set Point) :=
  (broken S 0).filter fun A => ∃ p q, p ≠ q ∧ line p q = l ∧ A ∈ flanked S p q

def guarded (S : Finset Point) := (ordinaryLines S).biUnion (guardedAt S)

theorem flanked_broken (hpq : p ≠ q) (ho : (pointsOn S (line p q)).card = 2)
    (ha : A ∈ flanked S p q) : A ∈ broken S 0 := by
  obtain ⟨hc,ht,hp,hq⟩ := mem_filter.mp (mem_filter.mp ha).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc,?_⟩,ht⟩
  intro h
  have := h.good.2 _ hp _ hq hpq
  omega

theorem guarded_subset (S : Finset Point) : guarded S ⊆ broken S 0 := by
  intro A ha
  obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp h).1

theorem guarded_exit (ha : A ∈ guarded S) (he : (forward S A 0).Nonempty) :
    Surrounded S A := by
  obtain ⟨l,hl,hm⟩ := mem_biUnion.mp ha
  obtain ⟨_,p,q,hpq,rfl,hf⟩ := mem_filter.mp hm
  obtain ⟨ht₀,hb,hc⟩ := mem_filter.mp hf
  obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp ht₀
  obtain ⟨x,hx⟩ := he
  have hg := good_of_forward hx
  have hm := (mem_filter.mp hx).1
  have ho := (mem_ordinaryLines.mp hl).2
  have ho' := pair_reverse hpq (corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq ho.le)
  have hxp : x ≠ p := by
    rintro rfl
    have := ht.adjacent_regular hp hq hpq hg
    omega
  have hxq : x ≠ q := by
    rintro rfl
    have := ht.adjacent_regular hq hp hpq.symm hg
    rw [ho',show ({x,p} : Finset Point).card = 2 by simp [hpq.symm]] at this
    omega
  intro r hr
  rcases (show Face S A p q x from ⟨ht,hp,hq,hm,hpq,hxp.symm,hxq.symm⟩).cases hr with
    rfl | rfl | rfl
  exacts [(mem_filter.mp hb).2.1,(mem_filter.mp hc).2.1,hg.1]

theorem flanked_unique (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hpq : p ≠ q) (ho : pointsOn S (line p q) = {p,q})
    (ha : A ∈ flanked S p q) {x y : Point} (hx : x ∈ sides S A) (hy : y ∈ sides S A)
    (hxy : x ≠ y) (hl : line x y ∈ ordinaryLines S) : line x y = line p q := by
  obtain ⟨ht,hb,hc⟩ := mem_filter.mp ha
  obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp ht
  obtain ⟨r,hr,hrp,hrq,_⟩ := ht.third hp hq hpq
  have f : Face S A p q r := ⟨ht,hp,hq,hr,hpq,hrp.symm,hrq.symm⟩
  have hp' := f.second_large hs hn ho (mem_filter.mp hb).2.1
  have hq' := f.cycle.swap.second_large hs hn (pair_reverse hpq ho) (mem_filter.mp hc).2.1
  obtain ⟨hline,h2⟩ := mem_ordinaryLines.mp hl
  have hno : r ∉ line x y := by
    intro h
    have hn₁ : p ∉ line x y := by
      intro e
      rw [line_unique hline e h hrp.symm] at h2
      omega
    have hn₂ : q ∉ line x y := by
      intro e
      rw [line_unique hline e h hrq.symm] at h2
      omega
    have h₁ := (f.cases hx).resolve_left (fun e => hn₁ (e ▸ left_mem_line x y))
    have h₂ := (f.cases hy).resolve_left (fun e => hn₁ (e ▸ right_mem_line x y))
    exact hxy ((h₁.resolve_left (fun e => hn₂ (e ▸ left_mem_line x y))).trans
      (h₂.resolve_left (fun e => hn₂ (e ▸ right_mem_line x y))).symm)
  symm
  apply line_unique (l := line p q) ⟨p,q,hpq,rfl⟩ _ _ hxy
  · rcases f.cases hx with e|e|e
    · exact e.symm ▸ left_mem_line _ _
    · exact e.symm ▸ right_mem_line _ _
    · exact (hno (e ▸ left_mem_line x y)).elim
  · rcases f.cases hy with e|e|e
    · exact e.symm ▸ left_mem_line _ _
    · exact e.symm ▸ right_mem_line _ _
    · exact (hno (e ▸ right_mem_line x y)).elim

theorem guarded_card (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    (guarded S).card = ∑ l ∈ ordinaryLines S, (guardedAt S l).card := by
  apply card_biUnion
  intro l hl k hk hne
  apply disjoint_left.mpr
  intro A ha hb
  obtain ⟨_,p,q,hpq,rfl,hf⟩ := mem_filter.mp ha
  obtain ⟨_,x,y,hxy,rfl,hg⟩ := mem_filter.mp hb
  obtain ⟨_,_,hp,hq⟩ := mem_filter.mp (mem_filter.mp hf).1
  obtain ⟨_,_,hx,hy⟩ := mem_filter.mp (mem_filter.mp hg).1
  have ho := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq
    (mem_ordinaryLines.mp hl).2.le
  exact hne (flanked_unique hs hn hpq ho hf hx hy hxy hk).symm

theorem guarded_price (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) :
    14 * (atOrdinary S l).card ≤ 24 + 4 * (guardedAt S l).card := by
  obtain ⟨hline,hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨hps,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hqs,hql⟩ := mem_pointsOn.mp hq
  have he := line_unique hline hpl hql hpq
  subst l
  have ho := corner_pair hps hqs hpq hc.le
  have h₁ : (flanked S p q).card ≤ (guardedAt S (line p q)).card := by
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨flanked_broken hpq hc ha,p,q,hpq,rfl,ha⟩
  have hh := weighted_corners hs hn hpq ho
  suffices (atOrdinary S (line p q)).card ≤ (interiorCorners S p q).card by omega
  apply card_le_card
  intro A ha
  obtain ⟨ha,x,hx,y,hy,hxy,he⟩ := mem_filter.mp ha
  obtain ⟨ha,hsmall⟩ := mem_filter.mp ha
  obtain ⟨ha,hall⟩ := mem_filter.mp ha
  have ht := (mem_filter.mp ha).2
  have hsub : pointsOn S (line p q) ⊆ sides S A := by
    rw [← he,corner_pair (sides_subset _ _ hx) (sides_subset _ _ hy) hxy (by rw [he,hc])]
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht.1,ht,hsub hp,hsub hq⟩,hall,hsmall⟩

theorem guarded_weight (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    14 * (innerBad S).card ≤ 24 * (ordinaryLines S).card + 4 * (guarded S).card +
      56 * highMass S := by
  have hu : (innerBad S).filter (NoHigh S) ⊆
      (ordinaryLines S).biUnion (atOrdinary S) := by
    intro A ha
    obtain ⟨hm,hsmall⟩ := mem_filter.mp ha
    obtain ⟨h,ht⟩ := mem_filter.mp (mem_filter.mp hm).1
    have hg : ¬ Good S A := (mem_filter.mp h).2
    unfold Good at hg
    push Not at hg
    obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hg ht
    have := hsmall _ hp _ hq hpq
    have he := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq (by omega)
    exact mem_biUnion.mpr ⟨line p q,mem_ordinaryLines.mpr ⟨⟨p,q,hpq,rfl⟩,by simp [he,hpq]⟩,
      mem_filter.mpr ⟨ha,p,hp,q,hq,hpq,rfl⟩⟩
  have hb := (card_le_card hu).trans card_biUnion_le
  have hh := sum_le_sum (s := ordinaryLines S) fun _ => guarded_price hs hn
  rw [← mul_sum,sum_add_distrib,← mul_sum,← guarded_card hs hn,
    sum_const,smul_eq_mul] at hh
  have := high_inner S
  rw [← card_filter_add_card_filter_not (NoHigh S)]
  omega

end Orchard.Dual

#print axioms Orchard.Dual.guarded_exit
#print axioms Orchard.Dual.guarded_card
#print axioms Orchard.Dual.guarded_weight
