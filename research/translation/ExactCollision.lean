import research.translation.CollisionExtend
import research.translation.CollisionDecoder
import research.translation.BandReadout
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

variable {L : ℝ}

theorem weight_to_observation {P : ℕ → Finset Point} (lp : 0 < L)
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hw : Tendsto (fun i => (weight (P i):ℝ)/scale (P i)) atTop (𝓝 L)) :
    Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) := by
  have s : Tendsto (fun i => scale (P i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have b := Band.bounds_of_weight lp hn hw (show (0:ℝ)<1 by norm_num)
  have er : Tendsto (fun i => error (P i)/scale (P i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (s.const_div_atTop (-(L^2)-1))
      (s.const_div_atTop 1) ?_ ?_
    · exact b.mono fun _ h => div_le_div_of_nonneg_right h.1.le (Real.sqrt_nonneg _)
    exact b.mono fun _ h => div_le_div_of_nonneg_right h.2.le (Real.sqrt_nonneg _)
  have e := ((er.add hw).add (s.const_div_atTop 2)).div_const 2
  rw [zero_add,add_zero] at e
  apply e.congr
  intro i
  unfold normalized error
  rw [div_mul_eq_div_div]
  ring

theorem extra_scale (hl : 1 ≤ L) :
    ∃ m : ℕ → ℕ,
      Tendsto (fun i => ((width i+2*m i:ℕ):ℝ)/Real.sqrt (size i+m i:ℕ)) atTop (𝓝 L) := by
  rcases hl.eq_or_lt with eq|gt
  · exact ⟨fun _ => 0,by simpa [← eq] using ratio⟩
  let c := (L-1)/2
  let m (i : ℕ) := ⌊c*Real.sqrt (size i)⌋₊
  have u : Tendsto (fun i => (m i:ℝ)/Real.sqrt (size i)) atTop (𝓝 c) :=
    Band.floor_scale (by unfold c;linarith) grow.2
  have s : Tendsto (fun i => Real.sqrt (size i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow.2)
  have v := ((u.div_atTop s).const_add 1).sqrt
  rw [add_zero,Real.sqrt_one] at v
  have a := (ratio.add (u.const_mul 2)).div v one_ne_zero
  rw [show (1+2*c)/1=L by unfold c;ring] at a
  refine ⟨m,a.congr ?_⟩
  intro i
  have z : 0 < (size i:ℝ) := by unfold size width;positivity
  have j : 1+(m i:ℝ)/Real.sqrt (size i)/Real.sqrt (size i) =
      ((size i:ℝ)+m i)/size i := by
    rw [← div_mul_eq_div_div,Real.mul_self_sqrt z.le,add_div,div_self z.ne']
  simp only [Pi.div_apply,j,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.sqrt_div (by positivity)]
  have p := Real.sqrt_pos.mpr z
  have d : 0 < Real.sqrt ((size i:ℝ)+m i) := by positivity
  field_simp

/-- Adding ordinary exterior sites scales the exact collision to every
fixed L ≥ 1. Only the equality of the two observations is used to transfer
the limit to the second sequence. -/
theorem all_scales_simple (hl : 1 ≤ L) :
    ∃ P Q : ℕ → Finset Point,
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => normalized (Q i)) atTop (𝓝 (L/2)) ∧
      (∀ i, (P i).card = (Q i).card ∧
        (linesOfSize (P i) 3).card = (linesOfSize (Q i) 3).card) ∧
      (∀ i, highLines (P i) = ∅ ∧ highLines (Q i) = ∅) ∧
      ∀ᶠ i in atTop, weight (P i)+1 = weight (Q i) := by
  have lp : 0 < L := by linarith
  obtain ⟨m,h⟩ := extra_scale hl
  let w (i) := width i+2*m i
  let n (i) := size i+m i
  have big : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) grow.2
  have l := (Band.regime (w := w) lp big h).large
  choose P Q a b eq c d t using fun i : ℕ => padded_simple (i+3) (by omega) (m i)
  have p (i) : (P i).card = n i := a i
  have q (i) : (Q i).card = n i := b i
  have v : ∀ᶠ i in atTop, weight (P i) = w i ∧ weight (Q i) = w i+1 := by
    filter_upwards [l] with i z
    have y : 3*(width i+1+2*m i) < n i := by unfold w at z; omega
    obtain ⟨c,d⟩ := t i y
    exact ⟨c,d.trans (by unfold w width;omega)⟩
  have hn : Tendsto (fun i => (P i).card) atTop atTop := by simp only [p];exact big
  have hw : Tendsto (fun i => (weight (P i):ℝ)/scale (P i)) atTop (𝓝 L) := by
    apply h.congr'
    filter_upwards [v] with i u
    rw [scale,p,u.1]
  have hd := weight_to_observation lp hn hw
  refine ⟨P,Q,hn,hd,hd.congr ?_,fun i => ⟨(p i).trans (q i).symm,eq i⟩,fun i => ⟨c i,d i⟩,?_⟩
  · intro i
    unfold normalized scale
    rw [← (raw_defect (P i)).2.1,← (raw_defect (Q i)).2.1,p,q,eq]
  exact v.mono fun i u => by rw [u.1,u.2]

theorem all_scales (hl : 1 ≤ L) :
    ∃ P Q : ℕ → Finset Point,
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => normalized (Q i)) atTop (𝓝 (L/2)) ∧
      (∀ i, (P i).card = (Q i).card ∧
        (linesOfSize (P i) 3).card = (linesOfSize (Q i) 3).card) ∧
      ∀ᶠ i in atTop, weight (P i)+1 = weight (Q i) := by
  obtain ⟨P,Q,n,d,e,f,_,g⟩ := all_scales_simple hl
  exact ⟨P,Q,n,d,e,f,g⟩

theorem fail_above (hl : 1 ≤ L) (F : ℕ → ℕ → ℤ) :
    ∃ P : ℕ → Finset Point, Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      ∀ᶠ i in atTop, F (P i).card (linesOfSize (P i) 3).card ≠ (weight (P i):ℤ) := by
  obtain ⟨P,Q,n,d,_,eq,t⟩ := all_scales hl
  obtain ⟨A,a,b,_,g⟩ := select_failure n d eq F
  exact ⟨A,a,b,t.mono g⟩

/-- A single decoder for the entire range below the threshold. -/
def centered (n t : ℕ) : ℤ :=
  let D : ℝ := (n.choose 2 - 3*t : ℕ)
  round (2*D/n+2*(D/(n*Real.sqrt n))^2)-2

theorem below (lp : 0 < L) (h : L < 1) : Reads centered L := by
  intro P n d
  filter_upwards [(Band.centered_readout lp).mpr h P n d] with i a
  unfold centered
  rw [(raw_defect _).2.1]
  exact a.symm

/-- No continuity, asymptotic form or computability constraint is imposed. -/
theorem decoder_threshold (lp : 0 < L) :
    (∃ F : ℕ → ℕ → ℤ, Reads F L) ↔ L < 1 := by
  constructor
  · rintro ⟨F,u⟩
    by_contra! h
    obtain ⟨P,n,d,g⟩ := fail_above h F
    obtain ⟨_,a,b⟩ := ((u P n d).and g).exists
    exact b a
  exact fun h => ⟨centered,below lp h⟩

#print axioms all_scales
#print axioms decoder_threshold

end Spectrum.Collision
end Orchard.RealRows.TheoremC
