import research.translation.BandCover
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

/-- The spectrum is defined from the observation alone. -/
def values (n w : ℕ) : Set ℝ :=
  {x | ∃ S : Finset Point, S.card = n ∧ weight S = w ∧ x = value n w S}

theorem finite (n w : ℕ) : (values n w).Finite := by
  refine ((Set.finite_Iic (n.choose 2)).image
    (fun D => shift n w D/(w:ℝ)^2)).subset ?_
  rintro _ ⟨S,rfl,_,rfl⟩
  exact ⟨defects S,show defects S ≤ S.card.choose 2 by
    rw [← (raw_defect S).2.1]; exact Nat.sub_le ..,rfl⟩

variable {n w : ℕ → ℕ} {L β : ℝ}

theorem Regime.same (g : Regime n w β) :
    ∀ᶠ i in atTop, spectrum (n i) (w i) = values (n i) (w i) := by
  filter_upwards [g.large] with i a
  ext x
  simp only [spectrum,values,Set.mem_ofPred_eq,canonical a.2.2 a.1 (by omega),and_assoc]

/-- Both directions use the same threshold for all target points.
The equality of the two spectra includes all projective parents. -/
theorem critical_band (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    (∀ᶠ i in atTop, spectrum (n i) (w i) = values (n i) (w i) ∧
      (values (n i) (w i)).Nonempty) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, Covers (values (n i) (w i)) ε) ∧
    Tendsto (fun i => Metric.hausdorffDist (values (n i) (w i)) (Set.Icc 0 1)) atTop (𝓝 0) := by
  have g := regime lp hn hw
  have h (ε : ℝ) (p : 0 < ε) : ∀ᶠ i in atTop, Covers (values (n i) (w i)) ε := by
    filter_upwards [g.same,g.both p] with i e b
    rwa [← e]
  obtain ⟨ne,l⟩ := limit_of_covers h
  exact ⟨g.same.and ne,h,l⟩

theorem model_band (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    (∀ᶠ i in atTop, (spectrum (n i) (w i)).Nonempty) ∧
    Tendsto (fun i => Metric.hausdorffDist (spectrum (n i) (w i)) (Set.Icc 0 1)) atTop (𝓝 0) :=
  limit_of_covers fun _ p => (regime lp hn hw).both p

/-- Even a moving target can be followed with the prescribed sizes and
the exact prescribed integer weights for every sufficiently large index. -/
theorem track (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L))
    (z : ℕ → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ P : ℕ → Finset Point,
      (∀ᶠ i in atTop, (P i).card = n i ∧ weight (P i) = w i) ∧
      Tendsto (fun i => value (n i) (w i) (P i) - z i) atTop (𝓝 0) := by
  obtain ⟨ne,h,_⟩ := critical_band lp hn hw
  let V (i : ℕ) := values (n i) (w i)
  have ex (i : ℕ) : ∃ S : Finset Point, (V i).Nonempty →
      S.card = n i ∧ weight S = w i ∧
        ∀ x ∈ V i, dist (z i) (value (n i) (w i) S) ≤ dist (z i) x := by
    by_cases a : (V i).Nonempty
    · have f : (V i).Finite := finite _ _
      obtain ⟨x,hx,u⟩ := f.toFinset.exists_min_image (dist (z i)) (by simpa using a)
      obtain ⟨S,c,w',rfl⟩ := (f.mem_toFinset.mp hx : x ∈ values (n i) (w i))
      exact ⟨S,fun _ => ⟨c,w',fun y m => u y (f.mem_toFinset.mpr m)⟩⟩
    exact ⟨∅,fun b => (a b).elim⟩
  choose P k using ex
  refine ⟨P,ne.mono (fun i a => ⟨(k i a.2).1,(k i a.2).2.1⟩),Metric.tendsto_nhds.mpr ?_⟩
  intro ε p
  filter_upwards [ne,h ε p] with i a b
  obtain ⟨x,hx,u⟩ := b.2 _ (hz i)
  simpa only [Real.dist_eq,sub_zero,abs_sub_comm (z i)] using
    ((k i a.2).2.2 x hx).trans_lt u

#print axioms critical_band
#print axioms model_band
#print axioms track

end Spectrum.Band
end Orchard.RealRows.TheoremC
