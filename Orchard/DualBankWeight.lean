import Orchard.DualBankSquare

/-!
# The cost of all contested ordinary sides

A nonflanked triangle may occur at two different ordinary
crossings. Weighting the transposed incidence sum retains both.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {l : Set Point}

theorem bank_price (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) :
    37 * (atOrdinary S l).card ≤ 24 + ∑ A ∈ nearAt S l, bankRate S A := by
  obtain ⟨hline,hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨hps,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hqs,hql⟩ := mem_pointsOn.mp hq
  have he := line_unique hline hpl hql hpq
  subst l
  have ho := corner_pair hps hqs hpq hc.le
  have h₂ : (∑ A ∈ beside S p q, bankRate S A) ≤
      ∑ A ∈ nearAt S (line p q), bankRate S A := by
    apply sum_le_sum_of_subset
    intro A ha
    exact mem_filter.mpr ⟨beside_broken hpq hc ha,p,q,hpq,rfl,ha⟩
  have hh := bank_total hs hn hpq ho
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

theorem rate_total (S : Finset Point) :
    (∑ l ∈ ordinaryLines S, ∑ A ∈ nearAt S l, bankRate S A) =
      ∑ A ∈ broken S 0, (touch S A).card * bankRate S A := by
  conv => lhs; arg 2; ext l; rw [nearAt,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [← smul_eq_mul,← sum_const,touch,sum_filter]
  exact sum_congr rfl fun l _ => by simp [nearAt,ha]

theorem bank_incidence (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    37 * ((innerBad S).filter (NoHigh S)).card ≤
      24 * (ordinaryLines S).card +
        ∑ A ∈ broken S 0, (touch S A).card * bankRate S A := by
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
  have hh := sum_le_sum (s := ordinaryLines S) fun _ => bank_price hs hn
  rw [← mul_sum,sum_add_distrib,rate_total,
    sum_const,smul_eq_mul] at hh
  omega

end Orchard.Dual

#print axioms Orchard.Dual.bank_incidence
