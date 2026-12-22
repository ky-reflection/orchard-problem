import research.translation.PScale

/-! Quantitative stability from the original four goals. All inputs
to conditional_C are now terms in the local Lean import closure. -/
noncomputable section
open scoped Classical
namespace Orchard.RealRows.TheoremC

theorem pencil_goal : PencilGoal := by
  obtain ⟨N,no⟩ := grid_goal
  let a := max (2^10000) 2000000000
  refine ⟨max N (a^10000),?_⟩
  intro S c hn hd hc hl T ht he ho
  have ng := no S c ((le_max_left _ _).trans hn) hd hc hl
  obtain ⟨b,ha,lo,hi⟩ := Pencil.window ((le_max_right _ _).trans hn) (le_max_left _ _)
  have hb : 2000000000 ≤ b := (le_max_right _ _).trans ha
  have hs : 3 ≤ S.card := (show 3 ≤ b by omega).trans
    ((Nat.le_self_pow (by decide) b).trans lo)
  obtain ⟨M,m⟩ := Pencil.all_joints S
  let _ : Nonempty Rechart := ⟨⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,by simp [Homogeneous.det]⟩⟩
  choose! G hG using (fun O h => Pencil.chart S (m.1 O h))
  exact Pencil.finish m hG (Pencil.long_enough (by omega) lo) hs
    (Pencil.expenses hb lo hi (Pencil.d_bound (by omega) hi hd) ng
      (fun O h => ⟨m.1 O h,hG O h⟩)) ht he ho

theorem theorem_C : Statement :=
  conditional_one pencil_goal

#print axioms pencil_goal
#print axioms theorem_C

end Orchard.RealRows.TheoremC
