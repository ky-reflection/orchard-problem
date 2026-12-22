import Orchard.DualBeside

/-!
# Reversing incidence at a triangular sector

Count each ordinary corner at which at least one incident side has
a triangle on its other bank. Charges at different corners of the
same triangle must be retained with multiplicity.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {l : Set Point} {p q : Point}

def nearAt (S : Finset Point) (l : Set Point) :=
  (broken S 0).filter fun A => ∃ p q, p ≠ q ∧ line p q = l ∧ A ∈ beside S p q

def touch (S A : Finset Point) := (ordinaryLines S).filter fun l => A ∈ nearAt S l

theorem beside_broken (hpq : p ≠ q) (ho : (pointsOn S (line p q)).card = 2)
    (ha : A ∈ beside S p q) : A ∈ broken S 0 := by
  obtain ⟨hc,ht,hp,hq⟩ := mem_filter.mp (mem_filter.mp ha).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc,?_⟩,ht⟩
  intro h
  have := h.good.2 _ hp _ hq hpq
  omega

theorem beside_price (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) :
    34 * (atOrdinary S l).card ≤ 28 + 11 * (guardedAt S l).card + 3 * (nearAt S l).card := by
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
  have h₂ : (beside S p q).card ≤ (nearAt S (line p q)).card := by
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨beside_broken hpq hc ha,p,q,hpq,rfl,ha⟩
  have hh := beside_weight hs hn hpq ho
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

theorem touch_sum (S : Finset Point) :
    ∑ l ∈ ordinaryLines S, (nearAt S l).card = ∑ A ∈ broken S 0, (touch S A).card := by
  simp only [touch,card_eq_sum_ones,sum_filter]
  conv => lhs; arg 2; ext l; rw [nearAt,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  exact sum_congr rfl fun l _ => by simp [nearAt,ha]

theorem beside_total (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    34 * ((innerBad S).filter (NoHigh S)).card ≤
      28 * (ordinaryLines S).card + 11 * (guarded S).card +
      3 * ∑ A ∈ broken S 0, (touch S A).card := by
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
  have hh := sum_le_sum (s := ordinaryLines S) fun _ => beside_price hs hn
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← guarded_card hs hn,touch_sum,
    sum_const,smul_eq_mul] at hh
  omega

end Orchard.Dual

#print axioms Orchard.Dual.beside_total
