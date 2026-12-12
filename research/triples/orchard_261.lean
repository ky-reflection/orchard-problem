import triples.orchard_264

namespace OrchardCredit
open OrchardRange

theorem exclude_from_261 (n : Int) (hn : 261 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact first_exclusion _ hn (by omega)
  · exact OrchardIncidence.exclude_matrix_267 _ (by omega)

theorem conditional_upper_261 (n triples : Int) (hn : 261 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_261 n hn (reduction h))

theorem conditional_maximum_261 (n answer witness : Int) (hn : 261 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_261 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardCredit
#print axioms OrchardCredit.exclude_from_261
#print axioms OrchardCredit.conditional_upper_261
#print axioms OrchardCredit.conditional_maximum_261
