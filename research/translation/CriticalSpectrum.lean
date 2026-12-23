import research.translation.BandOffsets
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {L x : ℝ} {n w : ℕ → ℕ}

theorem floor_scale (lp : 0 < L) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => (⌊L*Real.sqrt (n i)⌋₊:ℝ)/Real.sqrt (n i)) atTop (𝓝 L) := by
  have s : Tendsto (fun i => Real.sqrt (n i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have a := (tendsto_const_nhds (x := L)).sub (s.const_div_atTop 1)
  rw [sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
  · filter_upwards [s.eventually_gt_atTop 0] with i p
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ p]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [s.eventually_gt_atTop 0] with i p
  exact (div_le_iff₀ p).mpr (Nat.floor_le (by positivity))

/-- A formulation using the observed defect alone. Every prescribed
sequence of sizes tending to infinity has exactly this limit set. -/
theorem offset_spectrum (lp : 0 < L) (hn : Tendsto n atTop atTop) (x : ℝ) :
    (∃ P : ℕ → Finset Point, (∀ i, (P i).card = n i) ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => error (P i)) atTop (𝓝 x)) ↔ x ∈ Set.Icc (-(L^2)) 0 := by
  constructor
  · rintro ⟨P,a,b,c⟩
    exact limit_mem lp (by simpa only [a] using hn : Tendsto (fun i => (P i).card) atTop atTop) b c
  intro h
  obtain ⟨P,a,_,b,c⟩ := attained (w := fun i => ⌊L*Real.sqrt (n i)⌋₊)
    lp hn (floor_scale lp hn) h
  exact ⟨P,a,b,c⟩

def Adjacent (n w : ℕ → ℕ) : Prop :=
  ∃ P Q : ℕ → Finset Point, (∀ i, (P i).card = n i ∧ (Q i).card = n i) ∧
    (∀ᶠ i in atTop, weight (P i) = w i ∧ weight (Q i) = w i+1) ∧
    Tendsto (fun i => 2*(defects (Q i):ℝ)/n i-2*(defects (P i):ℝ)/n i) atTop (𝓝 0)

theorem adjacent_scale (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    Tendsto (fun i => ((w i+1:ℕ):ℝ)/Real.sqrt (n i)) atTop (𝓝 L) := by
  have s : Tendsto (fun i => Real.sqrt (n i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using hw.add (s.const_div_atTop 1)

/-- Adjacent weights admit observations whose normalized triple counts
coalesce precisely at or above L = 1. This is not an assertion of equality
of the two integer counts at finite sizes. -/
theorem adjacent_iff (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    Adjacent n w ↔ 1 ≤ L := by
  have hq := adjacent_scale hn hw
  constructor
  · rintro ⟨P,Q,a,b,t⟩
    have p (i) := (a i).1
    have q (i) := (a i).2
    have u : Tendsto (fun i => (weight (P i):ℝ)/scale (P i)) atTop (𝓝 L) :=
      by
        apply hw.congr'
        filter_upwards [b] with i e
        rw [scale,p,e.1]
    have v : Tendsto (fun i => (weight (Q i):ℝ)/scale (Q i)) atTop (𝓝 L) :=
      by
        apply hq.congr'
        filter_upwards [b] with i e
        rw [scale,q,e.2]
    by_contra! bad
    let ε := (1-L^2)/4
    have ep : 0 < ε := by unfold ε; nlinarith
    have m := bounds_of_weight lp (by simp only [p]; exact hn) u ep
    have r := bounds_of_weight lp (by simp only [q]; exact hn) v ep
    obtain ⟨i,h,j,k,d⟩ := (b.and (m.and (r.and (t.eventually_le_const ep)))).exists
    have f := j.2
    have g := k.1
    unfold error at f g
    rw [p,h.1] at f
    rw [q,h.2] at g
    push_cast at g
    unfold ε at f g d ep
    linarith only [f,g,d,ep]
  intro a
  obtain ⟨P,p,b,_,l⟩ := attained lp hn hw (x := 0) ⟨by nlinarith,le_rfl⟩
  obtain ⟨Q,q,c,_,r⟩ := attained (w := fun i => w i+1) lp hn hq (x := -1) ⟨by nlinarith,by norm_num⟩
  refine ⟨P,Q,fun i => ⟨p i,q i⟩,b.and c,?_⟩
  have h := (r.sub l).add_const 1
  norm_num at h
  apply h.congr'
  filter_upwards [b,c] with i j k
  unfold error
  rw [p,q,j,k]
  push_cast
  ring

#print axioms offset_spectrum
#print axioms adjacent_iff

end Spectrum.Band
end Orchard.RealRows.TheoremC
