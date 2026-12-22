import Orchard.PencilArc

/-!
# Finite limits of arc lengths at smooth endpoint sites

A derivative in the pencil parameter can blow up at a tangency.
In a transverse projection at the limiting point the velocity
factor stays positive and bounded away from zero. Cauchy's mean
value theorem then controls differences of any interior primitive
by differences in that projection. This gives a finite limit at
each end without any assumed rate of approach.
-/

noncomputable section
open Set Filter Topology

namespace Orchard.ProjectiveCubic.CubicArc

variable {K : Curve} {x : ℝ → Pt K} {p : Pt K} {v F : ℝ → ℝ} {a b u w d m : ℝ}

theorem compare (h : CubicArc x v a b) (f : Frame p)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (v t) t)
    (hn : ∀ t ∈ Ioo a b, v t ≠ 0)
    (hm : 0 < m) (huw : u < w) (hi : Icc u w ⊆ Ioo a b)
    (hf : ∀ t ∈ Icc u w, f.den (x t).rep ≠ 0 ∧ m < f.flux (x t).rep) :
    m * dist (F u) (F w) ≤ dist (f.level (x u).rep) (f.level (x w).rep) := by
  let G (t : ℝ) := f.level (x t).rep
  let g (t : ℝ) := v t * f.flux (x t).rep
  have hg (t) (ht : t ∈ Icc u w) : HasDerivAt G (g t) t :=
    f.curve_level (h.rate t (hi ht)) (hf t ht).1
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F v huw
    (fun z hz => (hF z (hi hz)).continuousAt.continuousWithinAt)
    (fun z hz => hF z (hi (Ioo_subset_Icc_self hz))) G g
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hg z (Ioo_subset_Icc_self hz))
  have ht' := Ioo_subset_Icc_self ht
  have he' : G w-G u = f.flux (x t).rep * (F w-F u) := by
    apply mul_right_cancel₀ (hn _ (hi ht'))
    rw [he]
    unfold g
    ring
  have hb := (hf _ ht').2
  change _ ≤ dist (G u) (G w)
  rw [dist_comm (G u),dist_comm (F u),Real.dist_eq,Real.dist_eq,he',abs_mul,
    abs_of_pos (hm.trans hb)]
  exact mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)

theorem limit (h : CubicArc x v a b) (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (v t) t)
    (hn : ∀ t ∈ Ioo a b, v t ≠ 0) (hd : d ∈ Icc a b) :
    ∃ L, Tendsto F (𝓝[Ioo a b] d) (𝓝 L) := by
  let _ : (𝓝[Ioo a b] d).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  obtain ⟨f⟩ := frame_nonempty (x d)
  obtain ⟨m,hm,hm'⟩ := exists_between f.flux_self
  have hl : PointLimit x (𝓝[Ioo a b] d) (x d) :=
    (h.cont d hd).along (tendsto_id'.mpr (nhdsWithin_mono d Ioo_subset_Icc_self))
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let G (t : ℝ) := f.level (x t).rep
  have hg : ∀ᶠ t in 𝓝[Ioo a b] d, dist (G t) (G d) < m*ε/2 :=
    Metric.tendsto_nhds.mp (f.level_limit hl f.delta_ne) _ (by positivity)
  have hf : ∀ᶠ t in 𝓝[Ioo a b] d, f.den (x t).rep ≠ 0 ∧ m < f.flux (x t).rep :=
    (f.den_eventually hl).and ((f.flux_limit hl f.delta_ne).eventually (lt_mem_nhds hm'))
  obtain ⟨r,s,hrs,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp (hf.and hg))
  let A := Ioo r s ∩ Ioo a b
  have hA : A ∈ 𝓝[Ioo a b] d :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hrs.1 hrs.2)) self_mem_nhdsWithin
  have H (u) (hu : u ∈ A) (w) (hw : w ∈ A) (huw : u < w) : dist (F u) (F w) < ε := by
    have H₁ := Icc_subset_Ioo hu.2.1 hw.2.2
    have H₂ := Icc_subset_Ioo hu.1.1 hw.1.2
    have H₃ := h.compare f hF hn hm huw H₁ (fun _ ht => (hs (H₂ ht) (H₁ ht)).1)
    have H₄ : dist (G u) (G w) < m*ε := by
      linarith only [dist_triangle_right (G u) (G w) (G d),
        (hs hu.1 hu.2).2,(hs hw.1 hw.2).2]
    exact lt_of_mul_lt_mul_left (H₃.trans_lt H₄) hm.le
  refine ⟨F '' A,image_mem_map hA,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩
  rcases lt_trichotomy u w with hl|rfl|hr
  · exact H u hu w hw hl
  · rwa [dist_self]
  rw [dist_comm]
  exact H w hw u hu hr

end Orchard.ProjectiveCubic.CubicArc

#print axioms Orchard.ProjectiveCubic.CubicArc.compare
#print axioms Orchard.ProjectiveCubic.CubicArc.limit
