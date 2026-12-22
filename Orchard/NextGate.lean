import Orchard.CreditRuns
import Orchard.GateBill
import Orchard.DualRim

/-!
# Removing first turns next to a damaged central pair

A right turn is used only if there is another retained gap after it.
In that case the two chambers on the next central side are both good.
A first turn into a nontriangle can therefore be omitted when the
second crossing would reach a damaged central chamber. This also
removes its mark on the opposite bank.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x : Point} {l : Set Point}

def Ready (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ x ∈ sides S A, x ≠ p → x ∈ l → ∀ r, Regular S p x r →
    let B := flip (flip A x) r
    Good S B ∧ Good S (flip B p)

def NextGate (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  Good S A ∧ Good S (flip A p) ∧ (Ready S A p l → RefinedGate S A p l)

def nextLoadAt (S : Finset Point) (p : Point) : ℕ := directionPrice NextGate S p

def eligible (S : Finset Point) :=
  (enteringGood S (nontriangles S)).filter fun f =>
    ∃ r, Regular S f.2.1 f.2.2 r ∧ Good S (flip (flip f.1 f.2.2) r)

def discarded (S : Finset Point) := enteringGood S (nontriangles S) \ eligible S

def blockedNext (S : Finset Point) :=
  let T := enteringGood S (nontriangles S)
  (eligible S ∪ otherSide S (eligible S)) ∪
    (predecessors S (enteringGood S (failed S 0)) ∪ predecessors S (predecessors S T))

theorem next_gate_of_open (hs : Spans S) (hf : (A,p,x) ∈ flags S) (ha : Good S A)
    (hb : Good S (flip A p)) (hn : (A,p,x) ∉ blockedNext S) :
    NextGate S A p (line p x) := by
  obtain ⟨_,hp,hx,hpx⟩ := mem_flags.mp hf
  refine ⟨ha,hb,fun hh => refined_gate_of_open hs hf ha hb ?_⟩
  intro hm
  apply hn
  rcases mem_union.mp hm with h|h
  · apply mem_union_left
    rcases mem_union.mp h with h|h
    · obtain ⟨t,hr⟩ := Regular.third (sides_subset _ _ hp) (sides_subset _ _ hx)
        hpx (ha.2 _ hp _ hx hpx)
      exact mem_union_left _ (mem_filter.mpr
        ⟨h,t,hr,(hh x hx hpx.symm (right_mem_line _ _) t hr).1⟩)
    · obtain ⟨_,t,hr,ht⟩ := mem_filter.mp h
      have hg := (hh x hx hpx.symm (right_mem_line _ _) t hr).2
      have he : Good S (flip (flip (flip A p) t) x) := by
        rw [flip_comm _ t x,flip_comm A p x,flip_comm (flip A x) p t]
        exact hg
      exact mem_union_right _ (mem_filter.mpr ⟨hf,t,hr,mem_filter.mpr
        ⟨ht,x,hr.swap_last,he⟩⟩)
  · exact mem_union_right _ h

theorem blockedNext_bound (S : Finset Point) :
    (blockedNext S).card + 2 * (discarded S).card ≤ 6 * freeSides S + 2 * exits S := by
  let T := enteringGood S (nontriangles S)
  let U := enteringGood S (failed S 0)
  have ht : T.card ≤ 2 * freeSides S := enteringGood_sum _ _
  have hu : U.card ≤ 2 * exits S := enteringGood_le _
  have hd : (discarded S).card + (eligible S).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := otherSide_le S (eligible S)
  have := predecessors_le S U
  have := predecessors_le S T
  have := predecessors_le S (predecessors S T)
  have := card_union_le (eligible S) (otherSide S (eligible S))
  have := card_union_le (predecessors S U) (predecessors S (predecessors S T))
  have hh : (blockedNext S).card ≤ (eligible S ∪ otherSide S (eligible S)).card +
      (predecessors S U ∪ predecessors S (predecessors S T)).card := card_union_le _ _
  omega

theorem next_total (hs : Spans S) :
    (∑ p ∈ S, nextLoadAt S p) + 2 * (discarded S).card ≤
      2 * badCorners S + 6 * (broken S 0).card + 4 * exits S + 6 * freeSides S := by
  have hh : (∑ p ∈ S, nextLoadAt S p) ≤
      2 * (cost S 0 + exits S) + (blockedNext S).card :=
    bill_total (P := NextGate S) (T := blockedNext S)
      (fun hf => next_gate_of_open hs hf)
  have := cost_eq hs 0
  have := blockedNext_bound S
  omega

theorem Ready.antipode (h : Ready S A p l) (ha : A ∈ chambers S) (hp : p ∈ S) :
    Ready S (S \ A) p l := by
  intro x hx he hm r hr
  rw [antipode_sides ha] at hx
  dsimp only
  rw [antipode_flip _ hr.q_mem,antipode_flip _ hr.r_mem,antipode_flip _ hp]
  obtain ⟨hg,hg'⟩ := h x hx he hm r hr
  exact ⟨hg.antipode,hg'.antipode⟩

theorem NextGate.antipode (h : NextGate S A p l) (hp : p ∈ S) :
    NextGate S (S \ A) p l := by
  obtain ⟨hg,hb,hr⟩ := h
  rw [NextGate,antipode_flip _ hp]
  refine ⟨hg.antipode,hb.antipode,fun h => RefinedGate.antipode (hr ?_) hp⟩
  have ht := h.antipode (antipode_chamber hg.1.1) hp
  rwa [double_antipode hg.1.1] at ht

theorem next_symmetric : SymmetricTest NextGate := by
  intro S A p ha hp l
  refine ⟨fun h => ?_,fun h => h.antipode hp⟩
  have h' := h.antipode hp
  rwa [double_antipode ha] at h'

end Orchard.Dual

#print axioms Orchard.Dual.next_gate_of_open
#print axioms Orchard.Dual.blockedNext_bound
#print axioms Orchard.Dual.next_total
#print axioms Orchard.Dual.next_symmetric
