import triples.orchard_all
import triples.orchard_chain_rows
import triples.orchard_chain_boxes

/- One conditional theorem for the entire interval. The per-box accounts
   are arithmetic consequences to be supplied by the geometric reduction.
   The choice of a box and a scalar interval is proved, not supplied. -/
namespace OrchardChains
open OrchardRange
set_option maxHeartbeats 24000000

def EarlyInput (n : Int) : Prop :=
  ∃ A x T c : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧ 0 ≤ T ∧ 0 < c ∧
    ∀ q ∈ boxes, active q (key A) (bucket n).1 (bucket n).2 = true →
      q.loX ≤ x → x ≤ q.hiX → payable q = true → Accounts q (max n (bucket n).1) T c

theorem early_exclusion (n : Int) (hl : 270 ≤ n) (hu : n ≤ 281) :
    ¬ EarlyInput n := by
  rintro ⟨A,x,T,c,_,ha,hx,hy,ht,hc,hs⟩
  obtain ⟨q,hq,active',lo,hi,hn,hmax,hp⟩ := place n A x hl hu ha hx hy
  exact inconsistent q _ T c hq hn hmax hc ht (hs q hq active' lo hi hp)

def Input (n : Int) : Prop :=
  if n ≤ 281 then EarlyInput n else NumericalInput n

theorem exclude_from_270 (n : Int) (hn : 270 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact early_exclusion _ hn (by omega)
  · exact exclude_from_282 _ (by omega)

theorem conditional_upper_270 (n triples : Int) (hn : 270 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_270 n hn (reduction h))

theorem conditional_maximum_270 (n answer witness : Int) (hn : 270 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_270 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardChains
#print axioms OrchardChains.early_exclusion
#print axioms OrchardChains.exclude_from_270
#print axioms OrchardChains.conditional_upper_270
#print axioms OrchardChains.conditional_maximum_270
