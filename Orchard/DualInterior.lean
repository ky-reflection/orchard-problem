import Orchard.DualSurrounded

/-!
# Summing the surrounded failures

Charge a surrounded broken triangle with no high corner to its
ordinary vertex. Each ordinary vertex then pays for at most four
triangles on the lift. Retain the incidence bound at high corners.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {l : Set Point}

def innerBad (S : Finset Point) := (broken S 0).filter (Surrounded S)

def atOrdinary (S : Finset Point) (l : Set Point) :=
  ((innerBad S).filter (NoHigh S)).filter fun A =>
    ∃ p ∈ sides S A, ∃ q ∈ sides S A, p ≠ q ∧ line p q = l

theorem ordinary_contribution (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) : (atOrdinary S l).card ≤ 4 := by
  obtain ⟨hline,hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨hps,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hqs,hql⟩ := mem_pointsOn.mp hq
  have he := line_unique hline hpl hql hpq
  subst l
  have ho := corner_pair hps hqs hpq hc.le
  apply le_trans _ (interior_le_four hs hn hpq ho)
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

theorem ordinary_inner (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ((innerBad S).filter (NoHigh S)).card ≤ 4 * (ordinaryLines S).card := by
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
  rw [mul_comm]
  apply (card_le_card hu).trans
  apply card_biUnion_le_card_mul
  exact fun _ => ordinary_contribution hs hn

def highMass (S : Finset Point) : ℕ := ∑ l ∈ highLines S, (pointsOn S l).card

theorem mass_split (S : Finset Point) :
    mass S = 2 * (ordinaryLines S).card + highMass S := by
  unfold mass exceptional ordinaryLines linesOfSize highMass highLines
  conv => rhs; lhs; rhs; rw [card_eq_sum_ones]
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have := (mem_lines.mp hl).2
  split_ifs <;> omega

theorem high_two (ha : A ∈ broken S 0) (hn : ¬ NoHigh S A) :
    2 ≤ ∑ l ∈ highLines S, atCount S A l := by
  have ht := (mem_filter.mp ha).2
  unfold NoHigh at hn
  push Not at hn
  obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hn
  have hs := sides_subset _ _ hp
  have hs' := sides_subset _ _ hq
  have hl : line p q ∈ highLines S :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hs,hs',hpq⟩,rfl⟩,by omega⟩
  have he := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hpq.symm
  apply le_trans _ (single_le_sum (f := atCount S A) (fun _ _ => Nat.zero_le _) hl)
  apply one_lt_card.mpr
  exact ⟨p,mem_filter.mpr ⟨mem_pointsOn.mpr ⟨hs,left_mem_line _ _⟩,
    mem_filter.mpr ⟨ht.1,ht,hp,q,hq,hpq,rfl⟩⟩,
    q,mem_filter.mpr ⟨mem_pointsOn.mpr ⟨hs',right_mem_line _ _⟩,
    mem_filter.mpr ⟨ht.1,ht,hq,p,hp,hpq.symm,he.symm⟩⟩,hpq⟩

theorem high_inner (S : Finset Point) :
    ((innerBad S).filter (fun A => ¬ NoHigh S A)).card ≤ 4 * highMass S := by
  let U := (innerBad S).filter (fun A => ¬ NoHigh S A)
  have hsub : U ⊆ broken S 0 :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hh : U.card * 2 ≤ 8 * highMass S := by
    rw [← sum_const_nat (s := U) (f := fun _ => 2) (fun _ _ => rfl),highMass,mul_sum]
    apply le_trans (sum_le_sum fun _ ha => high_two (hsub ha) (mem_filter.mp ha).2)
    rw [sum_comm]
    apply sum_le_sum
    intro l hl
    apply le_trans _ (atCount_le (mem_filter.mp hl).1)
    exact sum_le_sum_of_subset hsub
  change U.card ≤ _
  omega

theorem inner_le (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    (innerBad S).card ≤ 4 * (ordinaryLines S).card + 4 * highMass S := by
  rw [← card_filter_add_card_filter_not (NoHigh S)]
  exact Nat.add_le_add (ordinary_inner hs hn) (high_inner S)

end Orchard.Dual

#print axioms Orchard.Dual.ordinary_inner
#print axioms Orchard.Dual.mass_split
#print axioms Orchard.Dual.high_inner
#print axioms Orchard.Dual.inner_le
