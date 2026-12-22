import Orchard.ArcRangeBand

/-!
# The two remaining angular rows after rounded eight-unit pricing

For 283 originals and 216 smooth labels, keep the actual failure
count in the endpoint test. The interior calculation is unchanged.
The other row has 217 smooth labels and needs no extra input.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (numbers belongs)

set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

variable {w : Frame} {d s q : Int}

def boundedEnd (w : Frame) (d s q : Int) : Prop :=
  ∃ A B : Int, w.size s q ≤ A ∧ w.size s q ≤ B ∧ A+B+s ≤ w.m ∧
    w.m-w.c-q-2*s ≤ A ∧ w.endFail s q A B ≤ d

def boundedPattern (w : Frame) (d : Int) : Prop :=
  ∃ s q : Int, 0 ≤ s ∧ s ≤ w.sMax ∧ 0 ≤ q ∧ q < w.d ∧ w.charge s q ≤ w.G ∧
    (s < w.common s q → boundedEnd w d s q ∨ w.Interior s q)

def endsAbove (w : Frame) (d s q : Int) : Bool :=
  let v := w.size s q
  (numbers (max v (w.m-w.c-q-2*s)) (w.m-s-v)).all (fun A =>
    (numbers v (w.m-s-A)).all (fun B => decide (d < w.endFail s q A B)))

def priceCheck (w : Frame) (d : Int) : Bool :=
  decide (basic w) && (numbers 0 (lastQ w)).all (fun q =>
    (numbers 0 (lastS w q)).all (fun s =>
      decide (w.G < w.charge s q) ||
        (decide (s < w.common s q) && endsAbove w d s q && w.innerScan s q)))

theorem excludePrice (h : priceCheck w d = true) : ¬ boundedPattern w d := by
  rintro ⟨s,q,hs,hs',hq,hq',hc,he⟩
  obtain ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hQ,hS⟩ := limits (of_decide_eq_true hb) hs hs' hq hq' hc
  have hr := List.all_eq_true.mp (List.all_eq_true.mp hh q (belongs hq hQ)) s (belongs hs hS)
  rcases Bool.or_eq_true_iff.mp hr with hbad|hok
  · have := of_decide_eq_true hbad
    omega
  obtain ⟨hpair,hi⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨hsize,hd⟩ := Bool.and_eq_true_iff.mp hpair
  rcases he (of_decide_eq_true hsize) with ⟨A,B,hA,hB,ht,hl,hf⟩|⟨A,B,T,hA,hB,hT,ht,hg⟩
  · have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hd A
      (belongs (by omega) (by omega))) B (belongs hB (by omega)))
    omega
  have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hi A (belongs (by omega) (by omega))) B
    (belongs hB (by omega))) T (belongs hT (by omega)))
  omega

def priced : Frame := ⟨283,216,374,87,143,209⟩

theorem checked216 : priceCheck priced 11004 = true := by decide +kernel
theorem checked217 : refineCheck (wide 283 217) = true := by decide +kernel

end Orchard.ArcRange

#print axioms Orchard.ArcRange.excludePrice
#print axioms Orchard.ArcRange.checked216
#print axioms Orchard.ArcRange.checked217
