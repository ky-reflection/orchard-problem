import Orchard.ArcRangeDirect

/-!
# Checking residual endpoint cases after the size test

A column q whose maximum number of omissions fails the direct test
is checked only between the first geometrically possible s and the
charge bound. Outside this interval the endpoint and interior cases
are both empty.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (numbers belongs)

variable {w : Frame} {s q : Int}

def firstS (w : Frame) (q : Int) : Int :=
  let t := w.c+q
  max 0 ((min (w.m-2*t) (max (w.a-t) (w.m-3*t))+2)/3)

def column (w : Frame) (q : Int) : Bool :=
  (numbers (firstS w q) (lastS w q)).all (fun s => w.reject s q)

def refineCheck (w : Frame) : Bool :=
  decide (basic w) && (numbers 0 (lastQ w)).all (column w)

theorem reject (hs : w.reject s q = true) (hc : w.charge s q ≤ w.G)
    (h : s < w.common s q → w.Endpoint s q ∨ w.Interior s q) : False := by
  rcases Bool.or_eq_true_iff.mp hs with he|he
  · have := of_decide_eq_true he
    omega
  obtain ⟨hpair,hi⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hsize,hd⟩ := Bool.and_eq_true_iff.mp hpair
  rcases h (of_decide_eq_true hsize) with he|he
  · obtain ⟨A,B,u,hA,hB,ht,hu,hq,hl,hf,hg⟩ := he
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hd A
      (belongs (by omega) (by omega))) B (belongs hB (by omega))
    rcases Bool.or_eq_true_iff.mp hx with hy|hy
    · have := of_decide_eq_true hy
      omega
    have := of_decide_eq_true (List.all_eq_true.mp hy u (belongs (by omega) hq))
    omega
  obtain ⟨A,B,T,hA,hB,hT,ht,hg⟩ := he
  have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hi A (belongs (by omega) (by omega))) B
    (belongs hB (by omega))) T (belongs hT (by omega)))
  omega

theorem lower (hs : 0 ≤ s)
    (hh : s < w.common s q → w.Endpoint s q ∨ w.Interior s q) :
    firstS w q ≤ s := by
  by_cases hm : s < w.common s q
  · have hf : w.size s q ≤ w.c+q+s := by
      rcases hh hm with ⟨A,B,u,_,hB,hAB,_,hu,hl,_⟩ | ⟨A,B,T,hA,hB,hT,hAB,_⟩
      · omega
      unfold Frame.common at hT
      omega
    unfold Frame.size Frame.initial Frame.common at hf
    unfold firstS
    dsimp only
    omega
  unfold Frame.common at hm
  unfold firstS
  dsimp only
  omega

theorem excludeRefined (h : refineCheck w = true) : ¬ w.Pattern := by
  intro hp
  obtain ⟨hb,hq⟩ := Bool.and_eq_true_iff.mp h
  have ha := of_decide_eq_true hb
  obtain ⟨s,q,hs,hs',hq₀,hq₁,hc,hd⟩ := hp (ready ha)
  obtain ⟨hQ,hS⟩ := limits ha hs hs' hq₀ hq₁ hc
  have hl := lower hs hd
  have hscan := List.all_eq_true.mp hq q (belongs hq₀ hQ)
  exact reject (List.all_eq_true.mp hscan s (belongs hl hS)) hc hd

end Orchard.ArcRange

#print axioms Orchard.ArcRange.lower
#print axioms Orchard.ArcRange.excludeRefined
