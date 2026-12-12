import triples.orchard_coverage
import triples.orchard_components

/- Scalar incidence and the infinite tail. All prices and rational
   arguments in this file are represented by integers. -/
namespace OrchardRange
set_option maxHeartbeats 12000000

abbrev Sums := SumsFor profiles

def FiniteInput (n : Int) : Prop :=
  ∃ (A : Nat) (T c : Int), A ≤ (covering n).cap ∧ 0 ≤ T ∧ 0 < c ∧
    ∀ b ∈ bands, eligible (covering n) (index (covering n) A) b = true → Sums n T c b

theorem no_sums (b : Band) (n T c : Int) (hb : b ∈ bands) (hn : b.ref ≤ n)
    (hc : 0 < c) (hl : b.l*c ≤ T) (hr : T ≤ b.r*c) : ¬ Sums n T c b :=
  no_sums_for b n T c (row_certificate b hb) hn hc hl hr

theorem finite_exclusion (n : Int) (hn : 283 ≤ n) (hu : n ≤ 1399) : ¬ FiniteInput n := by
  rintro ⟨A,T,c,hA,hT,hc,hs⟩
  obtain ⟨hf,hl,hr⟩ := cover_bounds n hn hu
  obtain ⟨b,hb,he,h₁,h₂⟩ :=
    scan_sound (covering n) (index (covering n) A) n T c hr hc
      (fun b hb h => (hs b hb h).1) bands (fun _ h => h) 0
      (listed _ _ hf hA) (by omega)
  have h := eligible_ref _ _ _ he
  exact no_sums b n T c hb (by omega) hc h₁ h₂ (hs b hb he)

/-- L is the largest line size. B and U count paths and omissions
    in a five-column cover at price eight. -/
def TailInput (n : Int) : Prop :=
  ∃ L B U : Int, 0 ≤ L ∧ 0 ≤ U ∧ L*(L-1) ≤ 2*(n-4) ∧
    8*B+U ≤ 87*n-630 ∧ n*(n-1) ≤ max 128 (2*L)*B + U

theorem tail_exclusion (n : Int) (hn : 1400 ≤ n) : ¬ TailInput n := by
  rintro ⟨L,B,U,hL,hU,hl,hb,hc⟩
  let M := max 128 (2*L)
  have hline : 87*L ≤ 4*(n-1) := by
    apply Classical.byContradiction
    intro h
    have h₁ := Int.mul_nonneg (show 0 ≤ 87*L-4*(n-1) by omega)
        (show 0 ≤ 87*(L-1) by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ 4*(n-1) by omega)
        (show 0 ≤ 87*(L-1)-(4*n-91) by omega)
    have h₃ := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ 16*n-15518 by omega)
    have eq : (87*L-4*(n-1))*(87*(L-1)) + 4*(n-1)*(87*(L-1)-(4*n-91)) =
        7569*(L*(L-1)-2*(n-4)) - (n*(16*n-15518)+60916) := by grind
    omega
  have hM : 128 ≤ M := by unfold M; omega
  have hcap : 87*M ≤ 8*(n-1) := by unfold M; omega
  have h₁ := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ 8*(n-1)-87*M by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ M-8 by omega) hU
  have h₃ := Int.mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ 87*n-630-(8*B+U) by omega)
  have eq : 8*(n*(n-1)-(M*B+U)) = n*(8*(n-1)-87*M) + (M-8)*U +
      M*(87*n-630-(8*B+U)) + 630*M := by grind
  change n*(n-1) ≤ M*B+U at hc
  omega

def NumericalInput (n : Int) : Prop :=
  if n ≤ 1399 then FiniteInput (max n 283) else TailInput n

theorem exclude_from_282 (n : Int) (hn : 282 ≤ n) : ¬ NumericalInput n := by
  unfold NumericalInput
  split
  · exact finite_exclusion _ (by omega) (by omega)
  · exact tail_exclusion _ (by omega)

theorem conditional_upper_282 (n triples : Int) (hn : 282 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → NumericalInput n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_282 n hn (reduction h))

/-- In addition to the reduction for the upper bound, assume a realisable
    witness whose ordered distinct triples have the cyclic count. -/
theorem conditional_maximum (n answer witness : Int) (hn : 282 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → NumericalInput n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_282 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardRange
#print axioms OrchardRange.conditional_maximum
#print axioms OrchardRange.no_sums
#print axioms OrchardRange.finite_exclusion
#print axioms OrchardRange.tail_exclusion
#print axioms OrchardRange.exclude_from_282
#print axioms OrchardRange.conditional_upper_282
