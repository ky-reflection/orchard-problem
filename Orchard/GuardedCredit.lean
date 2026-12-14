import Orchard.FrozenRuns
import Orchard.DualFlanked

/-!
# Paying for guarded failures at their regular endpoints

For a fixed triple intersection and a named third support at most
four triangles on the antipodal lift can use the other two supports.
Every guarded but nonsurrounded triangle without a high vertex has
two regular endpoints on its base. Both charge frozen directions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular Run System ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p q x r : Point} {l : Set Point}

def pending (S : Finset Point) := (guarded S \ innerBad S).filter (NoHigh S)

def requests (S : Finset Point) (r : Point) (l : Set Point) :=
  (chambers S).filter fun A => Tri S A ∧ ∃ p x, p ∈ sides S A ∧ x ∈ sides S A ∧
    Regular S p x r ∧ line p x = l

theorem regular_corners_le (hr : Regular S p x r) : (corners S p x).card ≤ 4 := by
  let f := fun A : Finset Point => (decide (p ∈ A),decide (Weak S A (cross p x)))
  have hi : Set.InjOn f ↑(corners S p x) := by
    intro A ha B hb he
    have he' : (p ∈ A ↔ p ∈ B) ∧ (Weak S A (cross p x) ↔ Weak S B (cross p x)) := by
      simpa only [f,Prod.mk.injEq,decide_eq_decide] using he
    obtain ⟨hA,_,hp,hx⟩ := mem_filter.mp ha
    obtain ⟨hB,_,hp',hx'⟩ := mem_filter.mp hb
    have h₁ := wall_sign hA hB hx hx' hr.p_mem hr.pq.symm he'.1 hr.r_mem hr.qr.symm hr.swap.col
    have h₂ := wall_sign hA hB hp hp' hr.r_mem hr.pr h₁ hr.q_mem hr.pq.symm hr.swap_last.col
    apply code_injective hr.pq ha hb
    simp only [cornerCode,Prod.mk.injEq,decide_eq_decide]
    exact ⟨he'.1,h₂,he'.2⟩
  have hc : (corners S p x).card ≤ (univ : Finset (Bool × Bool)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rwa [show (univ : Finset (Bool × Bool)).card = 4 by decide] at hc

theorem requests_le (S : Finset Point) (r : Point) (l : Set Point) :
    (requests S r l).card ≤ 4 := by
  by_cases hn : (requests S r l).Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨_,_,p,x,_,_,hr,rfl⟩ := mem_filter.mp ha
    apply le_trans _ (regular_corners_le hr)
    apply card_le_card
    intro B hb
    obtain ⟨hB,ht,q,y,hq,hy,hu,he⟩ := mem_filter.mp hb
    have hsub (t : Point) (hs : t ∈ S) (hl : t ∈ line p x) (hne : t ≠ r) :
        t ∈ sides S B := by
      rw [← he] at hl
      rcases (hu.mem_iff hs).mp hl with rfl|rfl|h
      exacts [hq,hy,(hne h).elim]
    exact mem_filter.mpr ⟨hB,ht,hsub _ hr.p_mem (left_mem_line _ _) hr.pr,
      hsub _ hr.q_mem (right_mem_line _ _) hr.qr⟩
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    decide

theorem pending_shape (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ pending S) :
    ∃ p q x, Face S A p q x ∧ ¬ Good S (flip A p) ∧ ¬ Good S (flip A q) ∧
      ¬ Tri S (flip A x) ∧ (pointsOn S (line p x)).card = 3 ∧
      (pointsOn S (line q x)).card = 3 := by
  obtain ⟨ha,hsmall⟩ := mem_filter.mp ha
  obtain ⟨ha,hn'⟩ := mem_sdiff.mp ha
  have hb := guarded_subset S ha
  obtain ⟨l,hl,hm⟩ := mem_biUnion.mp ha
  obtain ⟨_,p,q,hpq,rfl,hf⟩ := mem_filter.mp hm
  obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp hf
  obtain ⟨_,ht,hp,hq⟩ := mem_filter.mp ht
  obtain ⟨x,hx,hxp,hxq,_⟩ := ht.third hp hq hpq
  have f : Face S A p q x := ⟨ht,hp,hq,hx,hpq,hxp.symm,hxq.symm⟩
  have ho := (mem_ordinaryLines.mp hl).2
  have he := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq ho.le
  have hq' := f.cycle.swap.second_large hs hn (pair_reverse hpq he) (mem_filter.mp h₂).2.1
  refine ⟨p,q,x,f,?_,?_,?_,le_antisymm (hsmall _ hp _ hx f.pr)
    (f.second_large hs hn he (mem_filter.mp h₁).2.1),le_antisymm (hsmall _ hq _ hx f.qr) hq'⟩
  · intro h
    have := ht.adjacent_regular hp hq hpq h
    omega
  · intro h
    have := ht.adjacent_regular hq hp hpq.symm h
    rw [pair_reverse hpq he,show ({q,p} : Finset Point).card = 2 by simp [hpq.symm]] at this
    omega
  · intro h
    apply hn'
    refine mem_filter.mpr ⟨hb,?_⟩
    intro t ht
    rcases f.cases ht with rfl|rfl|rfl
    exacts [(mem_filter.mp h₁).2.1,(mem_filter.mp h₂).2.1,h]

theorem two_requests (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ pending S) :
    (2 : ℕ) ≤ ∑ r ∈ S, ∑ l ∈ frozenLines S r, if A ∈ requests S r l then 1 else 0 := by
  obtain ⟨p,q,x,f,hp,hq,hx,h₁,h₂⟩ := pending_shape hs hn ha
  obtain ⟨r,hr⟩ := Regular.third (sides_subset _ _ f.first) (sides_subset _ _ f.third) f.pr h₁
  obtain ⟨s,hu⟩ := Regular.third (sides_subset _ _ f.second) (sides_subset _ _ f.third) f.qr h₂
  have hne := f.cycle.cycle.different hs hr.swap hu.swap
  have hh : ¬ Good S (flip A x) := fun h => hx h.1
  have hl := frozen_line hs f.swap hr hh hp
  have hk := frozen_line hs f.cycle hu hh hq
  have h₃ : A ∈ requests S r (line p x) :=
    mem_filter.mpr ⟨f.tri.1,f.tri,p,x,f.first,f.third,hr,rfl⟩
  have h₄ : A ∈ requests S s (line q x) :=
    mem_filter.mpr ⟨f.tri.1,f.tri,q,x,f.second,f.third,hu,rfl⟩
  have hsub : ({r,s} : Finset Point) ⊆ S := insert_subset hr.r_mem (singleton_subset_iff.mpr hu.r_mem)
  apply le_trans _ (sum_le_sum_of_subset hsub)
  rw [sum_pair hne,show (2 : ℕ) = 1+1 from rfl]
  refine Nat.add_le_add ?_ ?_
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
    rw [ite_eq_left h₃]
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hk)
    rw [ite_eq_left h₄]

theorem pending_bound (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    (pending S).card ≤ 2 * frozenCount S := by
  have hh := sum_le_sum (s := pending S) fun _ h => two_requests hs hn h
  rw [sum_const,smul_eq_mul,sum_comm] at hh
  suffices (∑ r ∈ S, ∑ A ∈ pending S, ∑ l ∈ frozenLines S r,
      if A ∈ requests S r l then (1 : ℕ) else 0) ≤ 4 * frozenCount S by omega
  rw [frozenCount,mul_sum]
  apply sum_le_sum
  intro r _
  rw [sum_comm,mul_comm,← sum_const_nat (s := frozenLines S r) (f := fun _ => 4) (fun _ _ => rfl)]
  apply sum_le_sum
  intro l _
  rw [← sum_filter,← card_eq_sum_ones]
  exact le_trans (card_le_card fun _ h => (mem_filter.mp h).2) (requests_le S r l)

theorem guarded_credit (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 3 * ((pending S).card : ℤ) ≤
      (∑ p ∈ S, (nextLoadAt S p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) := by
  obtain ⟨c,hc⟩ := frozen_credit hs
  have := pending_bound hs hn
  exact ⟨c,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.regular_corners_le
#print axioms Orchard.Dual.requests_le
#print axioms Orchard.Dual.pending_shape
#print axioms Orchard.Dual.two_requests
#print axioms Orchard.Dual.pending_bound
#print axioms Orchard.Dual.guarded_credit
