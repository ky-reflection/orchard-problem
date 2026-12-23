import research.translation.CollisionLimit
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

/-- The decoder may be any function of the two integer observations. -/
def Reads (F : ℕ → ℕ → ℤ) (L : ℝ) : Prop :=
  ∀ P : ℕ → Finset Point, Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) →
    ∀ᶠ i in atTop, F (P i).card (linesOfSize (P i) 3).card = (weight (P i):ℤ)

theorem select_failure {P Q : ℕ → Finset Point} {b : ℝ}
    (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 b))
    (pairs : ∀ i, (P i).card = (Q i).card ∧
      (linesOfSize (P i) 3).card = (linesOfSize (Q i) 3).card)
    (F : ℕ → ℕ → ℤ) :
    ∃ A : ℕ → Finset Point, Tendsto (fun i => (A i).card) atTop atTop ∧
      Tendsto (fun i => normalized (A i)) atTop (𝓝 b) ∧
      (∀ i, A i = P i ∨ A i = Q i) ∧
      ∀ i, weight (P i)+1 = weight (Q i) →
        F (A i).card (linesOfSize (A i) 3).card ≠ (weight (A i):ℤ) := by
  let A (i : ℕ) := if F (P i).card (linesOfSize (P i) 3).card = (weight (P i):ℤ)
    then Q i else P i
  have obs (i) : (A i).card = (P i).card ∧
      (linesOfSize (A i) 3).card = (linesOfSize (P i) 3).card := by
    unfold A
    split
    · exact ⟨(pairs i).1.symm,(pairs i).2.symm⟩
    exact ⟨rfl,rfl⟩
  refine ⟨A,sizes.congr (fun i => (obs i).1.symm),small.congr ?_,?_,?_⟩
  · intro i
    unfold normalized scale
    rw [← (raw_defect (A i)).2.1,← (raw_defect (P i)).2.1,(obs i).1,(obs i).2]
  · intro i; unfold A; split <;> simp
  intro i d
  rw [(obs i).1,(obs i).2]
  unfold A
  split <;> omega

/-- Even among pure deletions one can force an error at every index. -/
theorem always_wrong (F : ℕ → ℕ → ℤ) :
    ∃ P : ℕ → Finset Point, Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (1/2)) ∧
      ∀ i, (P i).image lift ⊆ model (P i) ∧
        F (P i).card (linesOfSize (P i) 3).card ≠ (weight (P i):ℤ) := by
  obtain ⟨P,Q,n,_,h,_,a⟩ := collisions
  obtain ⟨A,s,d,m,g⟩ := select_failure (Q := Q) n h
    (fun i => ⟨(a i).1,(a i).2.1⟩) F
  refine ⟨A,s,d,fun i => ⟨?_,g i (a i).2.2.1⟩⟩
  rcases m i with e|e
  · rw [e];exact (a i).2.2.2.1
  rw [e];exact (a i).2.2.2.2

theorem no_decoder (F : ℕ → ℕ → ℤ) : ¬ Reads F 1 := by
  intro u
  obtain ⟨P,n,d,g⟩ := always_wrong F
  obtain ⟨i,h⟩ := (u P n d).exists
  exact (g i).2 h

#print axioms always_wrong
#print axioms no_decoder

end Spectrum.Collision
end Orchard.RealRows.TheoremC
