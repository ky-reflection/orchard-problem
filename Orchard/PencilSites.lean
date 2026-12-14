import Orchard.PencilReparam

/-!
# One unit of length for all adjacent grid sites

Translate one path to the initial site of a second path. Up to the
shorter length their endpoint values agree by local uniqueness.
Closure under the chord and tangent operation puts that endpoint
in the grid, precluding a strictly longer site-free arc.
-/

noncomputable section
open scoped Classical
open Set

namespace Orchard.ProjectiveCubic

variable {K : Curve} {P : Finset (Pt K)} {a b δ : ℝ} {x : ℝ → Pt K}

def GridClosed (P : Finset (Pt K)) : Prop := ∀ p ∈ P, ∀ q ∈ P, star p q ∈ P

theorem gridClosed_of_completion (o : Pt K) :
    letI := asGroup o (medial K)
    CompletionClosed (star o o) P → GridClosed P := by
  let _ := asGroup o (medial K)
  intro hc p hp q hq
  rw [← completion o (medial K)]
  exact hc p hp q hq

def SiteStep (P : Finset (Pt K)) (a : ℝ) : Prop :=
  0 < a ∧ ∃ x : ℝ → Pt K, UnitPath x 0 a ∧ x 0 ∈ P ∧ x a ∈ P ∧
    ∀ t ∈ Ioo 0 a, x t ∉ P

theorem SiteStep.not_lt (h : SiteStep P a) (k : SiteStep P b) (hc : GridClosed P) :
    ¬ a < b := by
  intro hab
  obtain ⟨ha,x,hx,hx₀,hx₁,_⟩ := h
  obtain ⟨_,y,hy,hy₀,_,hn⟩ := k
  have hu : UnitPath (fun t => plus (x 0) (x t) (y 0)) 0 a :=
    hx.translate (x 0) (y 0)
  have he := hu.end_eq (hy.restrict le_rfl hab.le) ha.le (zero_plus (x 0) (y 0))
  apply hn a ⟨ha,hab⟩
  rw [← he]
  exact hc (x 0) hx₀ _ (hc _ hx₁ _ hy₀)

theorem SiteStep.unique (h : SiteStep P a) (k : SiteStep P b) (hc : GridClosed P) :
    a = b := le_antisymm (le_of_not_gt (k.not_lt h hc)) (le_of_not_gt (h.not_lt k hc))

def GridScale (P : Finset (Pt K)) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ d, SiteStep P d → d = δ

theorem GridClosed.scale (hc : GridClosed P) : ∃ δ, GridScale P δ := by
  by_cases he : ∃ a, SiteStep P a
  · obtain ⟨a,h⟩ := he
    exact ⟨a,h.1,fun _ k => k.unique h hc⟩
  exact ⟨1,one_pos,fun d h => False.elim (he ⟨d,h⟩)⟩

theorem GridScale.single (hs : GridScale P δ) (h : UnitPath x a b)
    (hab : a < b) (ha : x a ∈ P) (hb : x b ∈ P) (hn : ∀ t ∈ Ioo a b, x t ∉ P) :
    b-a = δ := by
  apply hs.2
  refine ⟨sub_pos.mpr hab,_,h.shift,?_,?_,?_⟩
  · simpa only [add_zero] using ha
  · simpa only [add_sub_cancel] using hb
  intro t ht
  exact hn _ ⟨lt_add_of_pos_right _ ht.1,by linarith [ht.2]⟩

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.gridClosed_of_completion
#print axioms Orchard.ProjectiveCubic.SiteStep.unique
#print axioms Orchard.ProjectiveCubic.GridClosed.scale
#print axioms Orchard.ProjectiveCubic.GridScale.single
