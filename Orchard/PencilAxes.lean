import Orchard.PencilPolynomial
import Orchard.CubicStar

/-!
# The cubic polynomial of an actual projective pencil

Write a direction as U+tV and a point on that line as U+tV+xE.
The centre E may be any point off the curve. A polynomial root
x=a+bt would give the entire projective line spanned by U+aE
and V+bE, ruled out by the real hypotheses on the curve.
-/

noncomputable section
open Polynomial

namespace Orchard.ProjectiveCubic

open Homogeneous (det lift)
open OrchardPlane (Form)

structure PencilAxes (K : Curve) where
  E : Homogeneous
  U : Homogeneous
  V : Homogeneous
  off : value K.F E ≠ 0
  base : det U V E ≠ 0

namespace PencilAxes

variable {K : Curve}

/-- Choose the chart omitting the vertical direction. -/
def affine (K : Curve) (e : Point) (h : K.F.value e.1 e.2 ≠ 0) : PencilAxes K :=
  ⟨lift e,⟨1,0,0⟩,⟨0,1,0⟩,by rwa [value_lift],by simp [det,lift]⟩

variable (p : PencilAxes K)

def axis (t : ℝ) := comb p.U p.V 1 t

def slot (t x : ℝ) := comb (p.axis t) p.E 1 x

theorem slot_valid (t x : ℝ) : (p.slot t x).Valid := by
  apply det_valid (Q := p.V) (R := p.E)
  rw [slot,det_comb,axis,det_comb,det_repeat,det_repeat_outer]
  simpa using p.base

set_option maxHeartbeats 1600000 in
theorem polar_expansion (F : Form ℝ) (U V E : Homogeneous) (t : ℝ) :
    D F (comb U V 1 t) E =
      D F U E + t * (D F (comb U V 1 1) E - D F U E - D F V E) + t^2 * D F V E := by
  dsimp only [D,dot,gradient,comb]
  ring1

def polynomial : PencilPolynomial where
  lead := value K.F p.E
  nonzero := p.off
  quad := C (D K.F p.E p.U)+C (D K.F p.E p.V)*X
  linear := C (D K.F p.U p.E)+
    C (D K.F (comb p.U p.V 1 1) p.E-D K.F p.U p.E-D K.F p.V p.E)*X+
    C (D K.F p.V p.E)*X^2
  const := C (value K.F p.U)+C (D K.F p.U p.V)*X+C (D K.F p.V p.U)*X^2+
    C (value K.F p.V)*X^3
  degree₂ := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  degree₁ := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))) ((natDegree_C_mul_le _ _).trans (by simp))
  degree₀ := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_
      ((natDegree_C_mul_le _ _).trans (by simp)))) ((natDegree_C_mul_le _ _).trans (by simp))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))

theorem eval_slot (t x : ℝ) :
    p.polynomial.atRoot t x = value K.F (p.slot t x) := by
  rw [slot,value_comb,axis,value_comb,D_comb,polar_expansion]
  simp only [PencilPolynomial.atRoot,polynomial,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  ring

theorem nonvanishing_line {L M : Homogeneous} (hi : Independent L M) :
    ∃ t : ℝ, value K.F (comb L M 1 t) ≠ 0 := by
  by_contra! hn
  have h₁ := hn 0
  have h₂ := hn 1
  have h₃ := hn (-1)
  have h₄ := hn 2
  rw [value_comb] at h₁ h₂ h₃ h₄
  have hl : value K.F L = 0 := by linarith only [h₁]
  have hm : value K.F M = 0 := by linarith only [h₁,h₂,h₃,h₄]
  have h₅ : D K.F L M = 0 := by linarith only [h₁,h₂,h₃,h₄]
  have h₆ : D K.F M L = 0 := by linarith only [h₁,h₂,h₃,h₄]
  obtain ⟨a,b,he⟩ := no_projective_line K.full K.noLine hi
  exact he (by rw [value_comb,hl,hm,h₅,h₆]; ring)

theorem noLine : p.polynomial.NoLine := by
  intro a b
  let L := comb p.U p.E 1 a
  let M := comb p.V p.E 1 b
  have hi : Independent L M := by
    refine ⟨p.E,?_⟩
    unfold L M
    rw [det_comb,det_repeat_outer,det_flip,det_comb,det_repeat_outer,det_flip p.V p.U]
    simpa using p.base
  obtain ⟨t,ht⟩ := nonvanishing_line (K := K) hi
  have he : p.slot t (a+t*b) = comb L M 1 t := by
    apply Homogeneous.ext <;> dsimp only [slot,axis,L,M,comb] <;> ring
  exact ⟨t,by rwa [eval_slot,he]⟩

def profile : PencilProfile := p.polynomial.profile p.noLine

end PencilAxes
end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.PencilAxes.eval_slot
#print axioms Orchard.ProjectiveCubic.PencilAxes.noLine
