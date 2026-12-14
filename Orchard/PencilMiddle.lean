import Orchard.PencilComparison
import Orchard.PencilMeans
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The middle root from a monotone inverse

On [-1,1] the cubic 3u-u³ increases from -2 to 2. Normalizing by
the positive square root of P expresses the middle root by a single
continuous inverse, including the two possible double-root limits.
-/

noncomputable section
open Set Polynomial

namespace Orchard.PencilProfile

def discr (p : PencilProfile) : Polynomial ℝ := C 4 * p.P^3 - p.Q^2

theorem discr_eval (p : PencilProfile) (t : ℝ) :
    p.discr.eval t = 4 * p.P.eval t ^ 3 - p.Q.eval t ^ 2 := by simp [discr]

theorem discr_ne (p : PencilProfile) : p.discr ≠ 0 :=
  sub_ne_zero.mpr (p.no_constant (s := -1) (k := 4) (by norm_num)).symm

theorem discr_degree (p : PencilProfile) : p.discr.natDegree ≤ 6 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le ((natDegree_C_mul_le _ _).trans ?_)
  · rw [natDegree_pow]
    have := p.degreeQ
    omega
  rw [natDegree_pow]
  have := p.degreeP
  omega

def Visible (p : PencilProfile) (t : ℝ) : Prop := 0 < p.P.eval t ∧ 0 ≤ p.discr.eval t

variable {p : PencilProfile} {t : ℝ}

theorem visible_of_pos (h : 0 < p.discr.eval t) : p.Visible t := by
  refine ⟨?_,h.le⟩
  rw [discr_eval] at h
  by_contra! hn
  have hh : p.P.eval t ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  linarith only [hh,h,sq_nonneg (p.Q.eval t)]

def middleMap (u : ℝ) := 3*u-u^3
def middleDeriv (u : ℝ) := 3-3*u^2

theorem middleMotion : PositiveMotion middleMap middleDeriv (-1) 1 := by
  have hd (t : ℝ) : HasDerivAt middleMap (middleDeriv t) t := by
    have h := hasDerivAt_id' t
    convert (h.const_mul 3).sub (h.pow 3) using 1
    · funext u
      rfl
    simp [middleDeriv]
  refine ⟨fun t _ => (hd t).continuousAt.continuousWithinAt,fun t _ => hd t,?_⟩
  intro t ht
  unfold middleDeriv
  nlinarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]

theorem middleMap_ends : middleMap (-1) = -2 ∧ middleMap 1 = 2 := by
  norm_num [middleMap]

def scale (p : PencilProfile) (t : ℝ) := Real.sqrt (p.P.eval t)
def argument (p : PencilProfile) (t : ℝ) := p.Q.eval t / p.scale t ^ 3
def normalized (p : PencilProfile) (t : ℝ) :=
  PositiveMotion.inverse middleMap (-1) 1 (p.argument t)
def middle (p : PencilProfile) (t : ℝ) := p.scale t * p.normalized t

namespace Visible

theorem scale_pos (h : p.Visible t) : 0 < p.scale t := Real.sqrt_pos.2 h.1

theorem square (h : p.Visible t) : p.scale t ^ 2 = p.P.eval t := Real.sq_sqrt h.1.le

theorem argument_abs (h : p.Visible t) : |p.argument t| ≤ 2 := by
  have hs := h.scale_pos
  rw [argument,abs_div,abs_of_pos (by positivity : 0 < p.scale t ^ 3),div_le_iff₀ (by positivity)]
  have hd := h.2
  rw [discr_eval,← h.square] at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hd]

theorem domain (h : p.Visible t) :
    p.argument t ∈ Icc (middleMap (-1)) (middleMap 1) := by
  rw [middleMap_ends.1,middleMap_ends.2]
  exact abs_le.mp h.argument_abs

theorem normalized_spec (h : p.Visible t) : p.normalized t ∈ Icc (-1) 1 ∧
    middleMap (p.normalized t) = p.argument t :=
  middleMotion.right (by norm_num) h.domain

theorem middle_root (h : p.Visible t) : p.value t (p.middle t) = 0 := by
  have hs := h.scale_pos
  have he := h.normalized_spec.2
  rw [middleMap,argument,eq_div_iff (by positivity)] at he
  rw [value,middle,← h.square,← he]
  ring

theorem middle_sq (h : p.Visible t) : p.middle t ^ 2 ≤ p.P.eval t := by
  have hu := h.normalized_spec.1
  have hh : p.normalized t ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]
  rw [middle,mul_pow,h.square]
  exact mul_le_of_le_one_right h.1.le hh

theorem middle_discr (h : p.Visible t) : p.discr.eval t =
    (p.P.eval t-p.middle t^2)^2*(4*p.P.eval t-p.middle t^2) := by
  have he := h.middle_root
  rw [value] at he
  have hq : p.Q.eval t = 3*p.P.eval t*p.middle t - p.middle t^3 := by linarith only [he]
  rw [discr_eval,hq]
  ring

theorem middle_strict (h : p.Visible t) (hd : 0 < p.discr.eval t) :
    p.middle t ^ 2 < p.P.eval t := by
  refine h.middle_sq.lt_of_ne ?_
  intro he
  rw [h.middle_discr,he,sub_self] at hd
  simp at hd

end Visible
end Orchard.PencilProfile

#print axioms Orchard.PencilProfile.discr_ne
#print axioms Orchard.PencilProfile.middleMotion
#print axioms Orchard.PencilProfile.Visible.middle_root
#print axioms Orchard.PencilProfile.Visible.middle_strict
