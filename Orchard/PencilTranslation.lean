import Orchard.PencilReflection
import Orchard.CubicUpper

/-!
# Translation preserves projective cubic velocity

A prescribed translation can be factored using two reflectors
chosen after the point of differentiation. Only finitely many
choices give a coincident slot at either reflection, so both steps
can use the ordinary secant formula even at a flex.
-/

noncomputable section
open scoped Classical
open Filter

namespace Orchard.ProjectiveCubic

variable {K : Curve} {x : ℝ → Pt K} {t s : ℝ}

theorem good_reflector (p : Pt K) :
    ∀ᶠ r in cofinite, r ≠ p ∧ star r p ≠ r ∧ star r p ≠ p := by
  filter_upwards [(Set.finite_singleton p).eventually_cofinite_notMem,
    (Set.finite_singleton (star p p)).eventually_cofinite_notMem,
    (finite_doubles p).eventually_cofinite_notMem] with r hr hs hh
  refine ⟨hr,?_,?_⟩
  · intro he
    exact hh ((congrArg (star r) he.symm).trans (star_star _ _))
  intro he
  exact hs ((star_star_right r p).symm.trans (congrArg (fun u => star u p) he))

theorem CurveRate.translate (h : CurveRate x t s) (o g : Pt K) :
    letI := asGroup o (medial K)
    CurveRate (fun u => x u+g) t s := by
  let _ := asGroup o (medial K)
  let _ := infinite_points K
  let y := x t+g
  have hi : Function.Injective (fun r : Pt K => r-g) := fun _ _ he => sub_left_inj.mp he
  obtain ⟨r,⟨hr,hr₁,hr₂⟩,hq,hq₁,hq₂⟩ :=
    ((good_reflector (x t)).and (hi.tendsto_cofinite.eventually (good_reflector y))).exists
  let q := r-g
  have he (u : ℝ) : star r (x u) = star q (x u+g) := by
    rw [← completion o (medial K) r (x u),← completion o (medial K) q (x u+g)]
    unfold q
    abel
  have ht (u : ℝ) : star q (star r (x u)) = x u+g := by rw [he,star_star]
  have h₁ : q ≠ star r (x t) := by rw [he]; exact hq₁.symm
  have h₂ : star q (star r (x t)) ≠ q := by rw [ht]; exact hq.symm
  have h₃ : star q (star r (x t)) ≠ star r (x t) := by rw [ht,he]; exact hq₂.symm
  have hh := (h.reflect hr hr₁ hr₂).reflect h₁ h₂ h₃
  rw [neg_neg,show (fun u => star q (star r (x u))) = (fun u => x u+g) from funext ht] at hh
  exact hh

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.good_reflector
#print axioms Orchard.ProjectiveCubic.CurveRate.translate
