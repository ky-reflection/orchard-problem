import Orchard.SectorWeight

/-!
# Improved joint credit from whole triple vertices

Charge both endpoints of each pending triangle to base requests and
one endpoint of each remaining side demand to a side request or a
discarded mark. Jointly this pays nine half-units per pending triangle,
three per side demand and one more per discarded mark.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p x q r : Point}

def claimCount (S : Finset Point) (T : Point → Set Point → Finset (Finset Point))
    (A : Finset Point) : ℕ :=
  ∑ r ∈ S, ∑ l ∈ frozenLines S r, if A ∈ T r l then 1 else 0

theorem sum_claims (S : Finset Point) (U : Finset (Finset Point)) (T : Point → Set Point → Finset (Finset Point)) :
    (∑ A ∈ U, claimCount S T A) ≤
      ∑ r ∈ S, ∑ l ∈ frozenLines S r, (T r l).card := by
  unfold claimCount
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [sum_comm]
  apply sum_le_sum
  intro l _
  rw [← sum_filter,← card_eq_sum_ones]
  exact card_le_card fun _ h => (mem_filter.mp h).2

theorem triple_claim (hs : Spans S) (hf : Face S A p x q) (hr : Regular S p x r)
    (hx : ¬ Tri S (flip A x)) (hp : ¬ Good S (flip A p)) (ha : ¬ Good S A) :
    A ∈ tripleBase S r (line p x) := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨hf.tri.1,hf.tri,p,x,hf.first,hf.second,hr,rfl⟩,?_⟩,ha,x,hf.second,
      right_mem_line _ _,hr.qr,hx⟩
  intro t ht hl
  rcases hf.cases ht with rfl|rfl|rfl
  exacts [hp,(fun h => hx h.1),(hf.outside hs hl).elim]

theorem pending_claims (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ pending S) :
    2 ≤ claimCount S (tripleBase S) A := by
  unfold claimCount
  obtain ⟨p,q,x,f,hp,hq,hx,h₁,h₂⟩ := pending_shape hs hn ha
  obtain ⟨r,hr⟩ := Regular.third (sides_subset _ _ f.first) (sides_subset _ _ f.third) f.pr h₁
  obtain ⟨s,hu⟩ := Regular.third (sides_subset _ _ f.second) (sides_subset _ _ f.third) f.qr h₂
  have hne := f.cycle.cycle.different hs hr.swap hu.swap
  have hm := guarded_subset S (mem_sdiff.mp (mem_filter.mp ha).1).1
  have hn' : ¬ Good S A := (mem_filter.mp (mem_filter.mp hm).1).2
  have hh : ¬ Good S (flip A x) := fun h => hx h.1
  have hl := frozen_line hs f.swap hr hh hp
  have hk := frozen_line hs f.cycle hu hh hq
  have hsub : ({r,s} : Finset Point) ⊆ S := insert_subset hr.r_mem (singleton_subset_iff.mpr hu.r_mem)
  apply le_trans _ (sum_le_sum_of_subset hsub)
  rw [sum_pair hne,show (2 : ℕ) = 1+1 from rfl]
  refine Nat.add_le_add ?_ ?_
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
    rw [ite_eq_left (triple_claim hs f.swap hr hx hp hn')]
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hk)
    rw [ite_eq_left (triple_claim hs f.cycle hu hx hq hn')]

theorem side_claim (hs : Spans S) (ha : A ∈ sideDemand S) (hn : A ∉ refunded S) :
    1 ≤ claimCount S (sideFees S) A := by
  obtain ⟨x,hx,l,hl,h⟩ := side_payment hs ha hn
  unfold claimCount
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
  rw [ite_eq_left h]

theorem triple_claims (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    3 * (pending S).card + (sideDemand S).card ≤ 4 * frozenCount S + (discarded S).card := by
  let U := sideDemand S \ refunded S
  have h₁ := (sum_le_sum (s := pending S) fun _ ha => pending_claims hs hn ha).trans
    (sum_claims S (pending S) (tripleBase S))
  have h₂ := (sum_le_sum (s := U) fun _ ha =>
    side_claim hs (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2).trans (sum_claims S U (sideFees S))
  have h₃ := total_weight hs
  rw [sum_const,smul_eq_mul] at h₁ h₂
  have h₄ : U.card + (sideDemand S ∩ refunded S).card = (sideDemand S).card :=
    card_sdiff_add_card_inter _ _
  have h₅ : (sideDemand S ∩ refunded S).card ≤ (discarded S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  omega

theorem triple_credit (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 3 * ((sideDemand S).card : ℤ) + (discarded S).card ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  obtain ⟨c,hc⟩ := frozen_credit hs
  rw [← Nat.cast_sum] at hc
  have := next_total hs
  have := triple_claims hs hn
  exact ⟨c,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.pending_claims
#print axioms Orchard.Dual.triple_claims
#print axioms Orchard.Dual.triple_credit
