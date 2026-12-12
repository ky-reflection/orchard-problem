import triples.orchard_credit
import triples.orchard_augment

/- Combined numerical conclusion starting with a matrix, or the explicit
   direct and tail accounts. The real configuration reduction is a premise. -/
namespace OrchardCredit
open OrchardRange
open OrchardChains (key active band)
open OrchardIncidence (FromMatrix Bills paid)
set_option maxHeartbeats 8000000

def First (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 154 ≤ A ∧ x ≤ 42 then Direct n A else
    Bills (max n (refN n)) (fun ps b =>
      ∃ q ∈ boxes, active q (key A) (refN n) (refN n+1) = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ payable q = true ∧
        ∃ r ∈ (net q).parts, ps = OrchardMesh.adjusted r ∧ b = band (net q) r)

theorem first_exclusion (n : Int) (hl : 261 ≤ n) (hu : n ≤ 266) : ¬ First n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · rename_i h
    exact direct_exclusion n A hl hu h.1 ha hs
  · rename_i h
    obtain ⟨T,c,ht,hc,hq⟩ := paid hs
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place n A x ha hx hy h
    have : n ≤ refN n+1 := by unfold refN; split <;> omega
    exact inconsistent q (max n (refN n)) T c hb (by omega) (by omega) hc ht
      (fun r hmem => hq _ _ ⟨q,hb,active',lo,hi,hp,r,hmem,rfl,rfl⟩)

def Input (n : Int) := if n ≤ 266 then First n else FromMatrix n

theorem exclude_from_264 (n : Int) (hn : 264 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact first_exclusion _ (by omega) (by omega)
  · exact OrchardIncidence.exclude_matrix_267 _ (by omega)

theorem conditional_upper_264 (n triples : Int) (hn : 264 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_264 n hn (reduction h))

theorem conditional_maximum_264 (n answer witness : Int) (hn : 264 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_264 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardCredit
#print axioms OrchardCredit.exclude_from_264
#print axioms OrchardCredit.conditional_upper_264
#print axioms OrchardCredit.conditional_maximum_264
