import Orchard.CubicLimits
import Mathlib.Order.Filter.Cofinite

/-!
# Approaching any smooth real point while avoiding a finite set

Use tangent and transverse directions U and T at P. For small t > 0
the two points P + t² U ± t T give opposite signs of the cubic.
A zero between them is smooth and distinct from P, and the resulting
family tends to P even when P lies at infinity.
-/

noncomputable section
open scoped Classical
open Filter Topology

namespace Orchard.ProjectiveCubic
open Homogeneous (det)

variable {C : Curve} {p q : Pt C}

private theorem eventually_choose {ι α : Type*} [Nonempty α] {l : Filter ι}
    {B : ι → α → Prop} (h : ∀ᶠ i in l, ∃ a, B i a) :
    ∃ f : ι → α, ∀ᶠ i in l, B i (f i) := by
  let f := fun i => if hi : ∃ a, B i a then Classical.choose hi else Classical.arbitrary α
  refine ⟨f,h.mono ?_⟩
  intro i hi
  dsimp only [f]
  rw [dite_eq_left hi]
  exact Classical.choose_spec hi

namespace Frame
variable (f : Frame p)

def offset (t u : ℝ) := comb f.tangent f.transverse t u

def sweep (t u : ℝ) := comb p.rep (f.offset t u) 1 t

def test (t u : ℝ) :=
  D C.F p.rep (f.offset t u) + t * D C.F (f.offset t u) p.rep + t^2 * value C.F (f.offset t u)

theorem sweep_value (t u : ℝ) : value C.F (f.sweep t u) = t * f.test t u := by
  rw [sweep,value_comb,p.zero,test]
  ring1

theorem test_limit {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {t u : ℝ}
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 u)) :
    Tendsto (fun i => f.test (a i) (b i)) l (𝓝 (f.test t u)) := by
  have hp := approaches_const (l := l) p.rep
  have hw := (approaches_const f.tangent).combination (approaches_const f.transverse) ha hb
  exact ((hp.polar hw C.F).add (ha.mul (hw.polar hp C.F))).add
    ((ha.pow 2).mul (hw.cubic C.F))

theorem test_continuous (t : ℝ) : Continuous (f.test t) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact f.test_limit (a := fun _ => t) (b := id) tendsto_const_nhds tendsto_id

theorem test_zero (u : ℝ) : f.test 0 u = u * D C.F p.rep f.transverse := by
  rw [test,offset,D_comb]
  ring1

theorem between :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Set.Icc (-1 : ℝ) 1, f.test t u = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have h₁ := f.test_limit ht (tendsto_const_nhds (x := (-1 : ℝ)))
  have h₂ := f.test_limit ht (tendsto_const_nhds (x := (1 : ℝ)))
  rw [f.test_zero,neg_one_mul] at h₁
  rw [f.test_zero,one_mul] at h₂
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rcases lt_or_gt_of_ne f.transverse_ne with hn | hp
  · filter_upwards [h₁.eventually_const_lt (neg_pos.mpr hn),h₂.eventually_lt_const hn]
      with t hleft hright
    exact intermediate_value_Icc' hle (f.test_continuous t).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f.test t 1) (f.test t (-1)) from ⟨hright.le,hleft.le⟩)
  · filter_upwards [h₁.eventually_lt_const (neg_neg_of_pos hp),h₂.eventually_const_lt hp]
      with t hleft hright
    exact intermediate_value_Icc hle (f.test_continuous t).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f.test t (-1)) (f.test t 1) from ⟨hleft.le,hright.le⟩)

theorem sweep_eq (t u : ℝ) :
    f.sweep t u = comb (comb p.rep f.tangent 1 (t^2)) f.transverse 1 (t*u) := by
  apply Homogeneous.ext <;> dsimp only [sweep,offset,comb] <;> ring1

theorem sweep_independent {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Independent p.rep (f.sweep t u) := by
  refine ⟨f.transverse,?_⟩
  have he : det p.rep (f.sweep t u) f.transverse = t^2 * f.delta := by
    dsimp only [sweep,offset,comb,delta,det]
    ring1
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ ht.ne') f.delta_ne

theorem sweep_limit {u : ℝ → ℝ}
    (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ Set.Icc (-1 : ℝ) 1) :
    Approaches (fun t => f.sweep t (u t)) (𝓝[>] (0 : ℝ)) p.rep := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he : Tendsto (fun t => t*u t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl := ht.neg
    rw [neg_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
    · filter_upwards [hu,hp] with t hud hpt
      simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hud.1 hpt.le
    · filter_upwards [hu,hp] with t hud hpt
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hud.2 hpt.le
  have hb := (approaches_const p.rep).combination (approaches_const f.tangent)
    (tendsto_const_nhds (x := (1 : ℝ))) (ht.pow 2)
  have hw := hb.combination (approaches_const f.transverse)
    (tendsto_const_nhds (x := (1 : ℝ))) he
  have hz : comb (comb p.rep f.tangent 1 (0^2)) f.transverse 1 0 = p.rep := by
    apply Homogeneous.ext <;> dsimp only [comb] <;> ring1
  rw [hz] at hw
  simpa only [sweep_eq] using hw

include f in
theorem near_points :
    ∃ x : ℝ → Pt C, PointLimit x (𝓝[>] (0 : ℝ)) p ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ≠ p := by
  let _ : Nonempty (Pt C) := ⟨p⟩
  obtain ⟨u,hu⟩ := eventually_choose f.between
  let X := fun t => f.sweep t (u t)
  have hw : Approaches X (𝓝[>] (0 : ℝ)) p.rep := f.sweep_limit (hu.mono fun _ h => h.1)
  have hs := (hw.polar (approaches_const f.transverse) C.F).eventually_ne f.transverse_ne
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ q : Pt C, Represents q (X t) ∧ q ≠ p := by
    filter_upwards [hu,hs,hp] with t ht hsm ht'
    have hi := f.sweep_independent ht' (u t)
    have hz : value C.F (X t) = 0 := by
      dsimp only [X]
      rw [f.sweep_value,ht.2,mul_zero]
    obtain ⟨q,a,ha,hq⟩ := point_exists C hi.symm.valid hz ⟨_,hsm⟩
    refine ⟨q,Represents.of_scale (a := a) ?_ ha,?_⟩
    · rw [← hq]
      exact represents_self _
    · rintro rfl
      exact hi.symm.ne_scaled a hq
  obtain ⟨x,hx⟩ := eventually_choose hex
  exact ⟨x,⟨X,hw,hx.mono fun _ h => h.1⟩,hx.mono fun _ h => h.2⟩

end Frame

theorem dense_cofinite (p : Pt C) :
    ∃ x : ℝ → Pt C, PointLimit x (𝓝[>] (0 : ℝ)) p ∧ Tendsto x (𝓝[>] (0 : ℝ)) cofinite := by
  obtain ⟨f⟩ := frame_nonempty p
  obtain ⟨x,hx,hn⟩ := f.near_points
  refine ⟨x,hx,le_cofinite_iff_eventually_ne.mpr ?_⟩
  intro q
  by_cases he : p = q
  · subst q
    exact hn
  · have hq : PointLimit (fun _ : ℝ => q) (𝓝[>] (0 : ℝ)) q :=
      ⟨_,approaches_const q.rep,Eventually.of_forall fun _ => represents_self _⟩
    exact hx.separate hq he

/-- An equality of two compositions of fixed chord involutions which
    fails at most at finitely many arguments in fact holds everywhere. -/
theorem extend_chords (a b c d : Pt C)
    (h : ∀ᶠ x in cofinite, star a (star b x) = star c (star d x)) (p : Pt C) :
    star a (star b p) = star c (star d p) := by
  obtain ⟨x,hx,ht⟩ := dense_cofinite p
  have limit (u v : Pt C) :
      PointLimit (fun t => star u (star v (x t))) (𝓝[>] (0 : ℝ)) (star u (star v p)) := by
    have hv := hx.star_left v ((ht.eventually (eventually_cofinite_ne v)).mono
      fun _ hn => Ne.symm hn)
    have hh := ((star_injective v).tendsto_cofinite.comp ht).eventually (eventually_cofinite_ne u)
    exact hv.star_left u (hh.mono fun _ hn => Ne.symm hn)
  exact (limit a b).unique (limit c d) (ht.eventually h)

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Frame.sweep_limit
#print axioms Orchard.ProjectiveCubic.dense_cofinite
#print axioms Orchard.ProjectiveCubic.extend_chords
