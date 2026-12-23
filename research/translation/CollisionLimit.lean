import research.translation.CollisionPair
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

/-- Start at k = 3, including the first finite collision at 342 sites. -/
def width (i : ℕ) := 6*(i+3)
def size (i : ℕ) := width i*(width i+1)

theorem grow : Tendsto width atTop atTop ∧ Tendsto size atTop atTop := by
  have h : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 6*(i+3);omega) tendsto_id
  exact ⟨h,tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) h⟩

theorem ratio : Tendsto (fun i => (width i:ℝ)/Real.sqrt (size i)) atTop (𝓝 1) := by
  have u : Tendsto (fun i => (width i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp grow.1)
  have v := ((tendsto_const_nhds (x := (1:ℝ))).sub (u.const_div_atTop 1)).sqrt
  rw [sub_zero,Real.sqrt_one] at v
  apply v.congr
  intro i
  have z : 0 < (width i:ℝ) := by unfold width; positivity
  have e : 1-1/((width i:ℝ)+1) = ((width i:ℝ)/Real.sqrt (size i))^2 := by
    rw [div_pow,Real.sq_sqrt (by positivity),size]
    push_cast
    field_simp
    ring
  rw [e,Real.sqrt_sq (by positivity)]

theorem half {P : ℕ → Finset Point} (n : ∀ i, (P i).card = size i)
    (d : ∀ i, 2*defects (P i)+3*width i = (width i+2)*size i) :
    Tendsto (fun i => normalized (P i)) atTop (𝓝 (1/2)) := by
  have u : Tendsto (fun i => (size i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow.2
  have s : Tendsto (fun i => Real.sqrt (size i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp u
  have l := ((ratio.add (s.const_div_atTop 2)).sub ((ratio.const_mul 3).div_atTop u)).div_const 2
  rw [add_zero,sub_zero] at l
  apply l.congr
  intro i
  have z : 0 < (size i:ℝ) := by unfold size width; positivity
  have p := Real.sqrt_pos.mpr z
  have e : 2*(defects (P i):ℝ)+3*width i = ((width i:ℝ)+2)*size i := by exact_mod_cast d i
  rw [normalized,scale,n]
  field_simp
  linarith only [e]

/-- The two sequences are fixed before any decoder is chosen. The
observation is identical at every index and the true weights are adjacent. -/
theorem collisions :
    ∃ P Q : ℕ → Finset Point,
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => (Q i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (1/2)) ∧
      Tendsto (fun i => normalized (Q i)) atTop (𝓝 (1/2)) ∧
      ∀ i, (P i).card = (Q i).card ∧
        (linesOfSize (P i) 3).card = (linesOfSize (Q i) 3).card ∧
        weight (P i)+1 = weight (Q i) ∧
        (P i).image lift ⊆ model (P i) ∧ (Q i).image lift ⊆ model (Q i) := by
  choose P Q a b c d e f g h j using fun i : ℕ => exact_pair (i+3) (by omega)
  have p (i) : (P i).card = size i := a i
  have q (i) : (Q i).card = size i := b i
  refine ⟨P,Q,by simp only [p];exact grow.2,by simp only [q];exact grow.2,
    half p f,half q (fun i => by rw [← g i];exact f i),?_⟩
  exact fun i => ⟨(p i).trans (q i).symm,c i,by rw [d i,e i],h i,j i⟩

theorem arbitrarily_large (N : ℕ) :
    ∃ S T : Finset Point, N ≤ S.card ∧ S.card = T.card ∧
      (linesOfSize S 3).card = (linesOfSize T 3).card ∧ weight S+1 = weight T := by
  obtain ⟨P,Q,n,_,_,_,h⟩ := collisions
  obtain ⟨i,hi⟩ := (n.eventually (eventually_ge_atTop N)).exists
  exact ⟨P i,Q i,hi,(h i).1,(h i).2.1,(h i).2.2.1⟩

#print axioms collisions

end Spectrum.Collision
end Orchard.RealRows.TheoremC
