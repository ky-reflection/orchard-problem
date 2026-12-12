import triples.orchard_scale
import triples.orchard_261

namespace OrchardScale
open OrchardRange
open OrchardChains (active band)
open OrchardIncidence (Bills)
set_option maxHeartbeats 8000000

def First (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 156 ≤ A then ∃ O v, Payment n A O v
    else if 148 ≤ A ∧ x ≤ 40 then Direct n A else
      Bills (max n 259) (fun ps b =>
        ∃ q ∈ boxes, active q (key A) 259 260 = true ∧
          q.loX ≤ x ∧ x ≤ q.hiX ∧ payable q = true ∧
          ∃ r ∈ (OrchardCredit.net q).parts, ps = OrchardMesh.adjusted r ∧
            b = band (OrchardCredit.net q) r)

theorem first_exclusion (n : Int) (hl : 258 ≤ n) (hu : n ≤ 260) : ¬ First n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · obtain ⟨O,v,hc⟩ := hs
    have := reduce_size n A O v hl hu ha (fun _ => hc)
    omega
  have ha' : A ≤ 155 := by omega
  split at hs
  · rename_i h
    exact direct_exclusion n A hl hu h.1 ha' hs
  · rename_i h
    obtain ⟨T,c,ht,hc,hq⟩ := OrchardIncidence.paid hs
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place A x ha' hx hy h
    exact inconsistent q (max n 259) T c hb (by omega) (by omega) hc ht
      (fun r hmem => hq _ _ ⟨q,hb,active',lo,hi,hp,r,hmem,rfl,rfl⟩)

def Input (n : Int) := if n ≤ 260 then First n else OrchardCredit.Input n

theorem exclude_from_258 (n : Int) (hn : 258 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact first_exclusion _ hn (by omega)
  · exact OrchardCredit.exclude_from_261 _ (by omega)

theorem conditional_upper_258 (n triples : Int) (hn : 258 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_258 n hn (reduction h))

theorem conditional_maximum_258 (n answer witness : Int) (hn : 258 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_258 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_258
#print axioms OrchardScale.conditional_upper_258
#print axioms OrchardScale.conditional_maximum_258
