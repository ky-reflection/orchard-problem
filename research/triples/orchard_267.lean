import triples.orchard_270
import triples.orchard_mesh_rows
import triples.orchard_mixed
import triples.orchard_near_proof

/- Unified numerical exclusion. The reduction to the arithmetic
   hypotheses for a configuration is an explicit assumption. -/
namespace OrchardMesh
open OrchardRange
open OrchardChains (active key)
set_option maxHeartbeats 24000000

def EarlyInput (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 154 ≤ A ∧ x ≤ 42 then DirectInput n A else
      ∃ T c : Int, 0 ≤ T ∧ 0 < c ∧
        ∀ q ∈ boxes, active q (key A) 268 269 = true →
          q.loX ≤ x → x ≤ q.hiX → payable q = true → Accounts q (max n 268) T c

theorem early_exclusion (n : Int) (hl : 267 ≤ n) (hu : n ≤ 269) :
    ¬ EarlyInput n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · rename_i h
    exact direct_exclusion n A hl hu h.1 ha hs
  · rename_i h
    obtain ⟨T,c,ht,hc,hq⟩ := hs
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place A x ha hx hy h
    exact inconsistent q _ T c hb (by omega) (by omega) hc ht (hq q hb active' lo hi hp)

def Input (n : Int) := if n ≤ 269 then EarlyInput n else OrchardChains.Input n

theorem exclude_from_267 (n : Int) (hn : 267 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact early_exclusion _ hn (by omega)
  · exact OrchardChains.exclude_from_270 _ (by omega)

theorem conditional_upper_267 (n triples : Int) (hn : 267 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_267 n hn (reduction h))

theorem conditional_maximum_267 (n answer witness : Int) (hn : 267 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_267 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardMesh
#print axioms OrchardMesh.early_exclusion
#print axioms OrchardMesh.exclude_from_267
#print axioms OrchardMesh.conditional_upper_267
#print axioms OrchardMesh.conditional_maximum_267
