import research.translation.PArc
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

/-- A directed start pays for at most two marked points, including ideal points. -/
def Ticket (S : Finset Point) (A : Set Point) (x y : Point) (O : Homogeneous) :=
  ∃ z w F, Window A x y z w ∧ Arc S A x y ∧ Arc S A y z ∧ Arc S A z w ∧
    Bil F ∧ Fits F x y z w ∧ Normal O ∧ On O A ∧ F O O = 0 ∧
    ∃ P Q, ∀ R, Normal R → On R A → F R R = 0 → R = P ∨ R = Q

theorem tickets (M : Finset Homogeneous) (S : Finset Point) (A : Set Point) (x y) :
    (M.filter (Ticket S A x y)).card ≤ 2 := by
  by_cases e : ∃ O, Ticket S A x y O
  · obtain ⟨_,z,w,F,h,a,b,c,f,u,_,_,_,P,Q,k⟩ := e
    apply le_trans _ (card_le_two (a := P) (b := Q))
    apply card_le_card
    intro R hr
    obtain ⟨_,z',w',G,h',_,b',c',g,v,n,o,s,_⟩ := mem_filter.mp hr
    obtain rfl := next_unique h.line a b b' h.ne.2.1 h'.ne.2.1
    obtain rfl := next_unique h.line b c c' h.ne.2.2.2.1 h'.ne.2.2.2.1
    simpa only [mem_insert,mem_singleton] using k R n o (h.unique g f v u o s)
  have he : M.filter (Ticket S A x y) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun R h => e ⟨R,(mem_filter.mp h).2⟩
  simp [he]

def paid (S : Finset Point) (A : Set Point) (x : Point) (O : Homogeneous) :=
  ∃ y, Ticket S A x y O

theorem four (M : Finset Homogeneous) (S : Finset Point) (a : IsLine A) (x) :
    (M.filter (paid S A x)).card ≤ 4 := by
  let T := (pointsOn S A).filter (Arc S A x)
  let f := fun y => M.filter (Ticket S A x y)
  have h : M.filter (paid S A x) ⊆ T.biUnion f := by
    intro O ho
    obtain ⟨m,y,k⟩ := mem_filter.mp ho
    obtain ⟨_,_,_,_,b,_⟩ := id k
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨b.right,b⟩,mem_filter.mpr ⟨m,k⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 2 (fun _ _ => tickets _ _ _ _ _)).trans
      (Nat.mul_le_mul_right 2 (arc_bound a S x))))

def axes (S : Finset Point) := (lines S).filter fun A => 5 ≤ (pointsOn S A).card
def marked (S : Finset Point) (t : ℕ) (A : Set Point) (O : Homogeneous) :=
  t ≤ ((pointsOn S A).filter fun x => paid S A x O).card

def reach (S : Finset Point) (t : ℕ) (O : Homogeneous) :=
  ((axes S).filter fun A => marked S t A O).biUnion (pointsOn S)

theorem reach_bound (M : Finset Homogeneous) (S : Finset Point) (t : ℕ) :
    t * (∑ O ∈ M, (reach S t O).card) ≤ 16 * defects S := by
  have cost : ∑ A ∈ axes S, (pointsOn S A).card * ((pointsOn S A).card-1) ≤
      2 * defects S := by
    rw [← card_linePairs S (L := axes S) (fun _ h => (mem_lines.mp (mem_filter.mp h).1).1),
      ← card_defectPairs]
    apply card_le_card
    intro e he
    obtain ⟨h,k,n,m⟩ := mem_linePairs.mp he
    exact mem_defectPairs.mpr ⟨h,k,n,ne_of_gt ((show 3 < 5 by decide).trans_le (mem_filter.mp m).2)⟩
  have h (O) : (reach S t O).card ≤ ∑ A ∈ axes S,
      if marked S t A O then (pointsOn S A).card else 0 := by
    rw [← sum_filter]
    exact card_biUnion_le
  apply (Nat.mul_le_mul_left t (sum_le_sum (s := M) (fun O _ => h O))).trans
  rw [sum_comm,mul_sum]
  apply le_trans _ (show 8 * (∑ A ∈ axes S, (pointsOn S A).card *
    ((pointsOn S A).card-1)) ≤ 16*defects S by omega)
  rw [mul_sum]
  apply sum_le_sum
  intro A ha
  let T := pointsOn S A
  have a := (mem_lines.mp (mem_filter.mp ha).1).1
  have rich : 5 ≤ T.card := (mem_filter.mp ha).2
  have b : (M.filter (marked S t A)).card * t ≤ T.card * 4 := by
    have u : (M.filter (marked S t A)).card * t ≤
        ∑ O ∈ M, (T.filter fun x => paid S A x O).card := by
      calc
        _ = ∑ _ ∈ M.filter (marked S t A), t := by simp
        _ ≤ ∑ O ∈ M.filter (marked S t A), (T.filter fun x => paid S A x O).card :=
          sum_le_sum fun _ e => (mem_filter.mp e).2
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    apply u.trans
    rw [← Grid.rowCount,Grid.transpose,Grid.rowCount]
    exact sum_le_card_nsmul _ _ 4 (fun _ _ => four M S a _)
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc,mul_comm t]
  apply (Nat.mul_le_mul_right T.card b).trans
  change T.card*4*T.card ≤ 8*(T.card*(T.card-1))
  rw [mul_right_comm T.card 4, mul_assoc, mul_left_comm 8]
  exact Nat.mul_le_mul_left _ (by omega)

end Orchard.RealRows.TheoremC.Pencil
