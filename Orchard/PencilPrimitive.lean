import Orchard.PencilEndpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitive of the intrinsic velocity on a closed arc

Integrate on compact subintervals of the open arc and extend
by the finite endpoint limits. No value of the velocity at the
endpoints is used.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace Orchard.ProjectiveCubic.CubicArc

variable {K : Curve} {x : ℝ → Pt K} {v : ℝ → ℝ} {a b : ℝ}

theorem primitive (h : CubicArc x v a b) (hab : a < b)
    (hc : ContinuousOn v (Ioo a b)) (hn : ∀ t ∈ Ioo a b, v t ≠ 0) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt F (v t) t := by
  obtain ⟨u,hu⟩ := exists_between hab
  let G (t : ℝ) := ∫ s in u..t, v s
  have hd (t) (ht : t ∈ Ioo a b) : HasDerivAt G (v t) t := by
    have hs : uIcc u t ⊆ Ioo a b := by
      rcases le_total u t with h₁|h₁
      · rw [uIcc_of_le h₁]
        exact Icc_subset_Ioo hu.1 ht.2
      rw [uIcc_of_ge h₁]
      exact Icc_subset_Ioo ht.1 hu.2
    exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  let F (t : ℝ) := limUnder (𝓝[Ioo a b] t) G
  have he (t) (ht : t ∈ Ioo a b) : F t = G t := by
    unfold F
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)]
    exact (hd _ ht).continuousAt.tendsto.limUnder_eq
  refine ⟨F,?_,?_⟩
  · apply continuousOn_closure_inter_setOf (s := Ioo a b) |>.mono
    intro t ht
    refine ⟨by rwa [closure_Ioo hab.ne],?_⟩
    exact (tendsto_nhds_limUnder (h.limit hab hd hn ht)).congr'
      (eventually_mem_nhdsWithin.mono fun _ hu' => (he _ hu').symm)
  intro t ht
  exact (hd t ht).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun _ hs => he _ hs)

end Orchard.ProjectiveCubic.CubicArc

#print axioms Orchard.ProjectiveCubic.CubicArc.primitive
