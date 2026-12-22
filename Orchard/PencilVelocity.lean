import Orchard.CubicLimits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp

/-!
# Velocities on a real projective cubic

Work with local homogeneous representatives, without requiring
a globally continuous normalization. The intrinsic speed is the
coefficient relating the determinant with the tangent velocity to
the polar of the cubic. A transverse test vector suffices.
-/

noncomputable section
open Filter Topology

namespace Orchard.ProjectiveCubic

open Homogeneous (det)
open OrchardPlane (Form)

variable {F : Form ℝ} {P Q V R : Homogeneous}
  {X : ℝ → Homogeneous} {t s : ℝ}

structure CoordDeriv (X : ℝ → Homogeneous) (t : ℝ) (V : Homogeneous) : Prop where
  x : HasDerivAt (fun u => (X u).x) V.x t
  y : HasDerivAt (fun u => (X u).y) V.y t
  z : HasDerivAt (fun u => (X u).z) V.z t

def TangentRate (F : Form ℝ) (P V : Homogeneous) (s : ℝ) : Prop :=
  ∀ W, det P V W = s*D F P W

theorem tangentRate_of_transverse (hp : value F P = 0) (hv : D F P V = 0)
    (hr : D F P R ≠ 0) (he : det P V R = s*D F P R) :
    TangentRate F P V s := by
  intro W
  have hh := dot_det (gradient F P) P V W R
  change det P V W * D F P R =
    det R V W * D F P P + det P R W * D F P V + det P V R * D F P W at hh
  rw [D_self,hp,hv,he] at hh
  apply mul_right_cancel₀ hr
  rw [hh]
  ring

theorem TangentRate.unique (h₁ : TangentRate F P V s)
    {r : ℝ} (h₂ : TangentRate F P V r) (hp : Smooth F P) : s=r := by
  obtain ⟨W,hW⟩ := hp
  exact mul_right_cancel₀ hW ((h₁ W).symm.trans (h₂ W))

theorem TangentRate.scale (h : TangentRate F P V s) (a b : ℝ) :
    TangentRate F (P.scale a) (comb P V b a) s := by
  intro W
  rw [det_scale_left,det_flip,det_comb,det_repeat,det_flip V P,h W,D_scale]
  ring

theorem CoordDeriv.approaches (h : CoordDeriv X t V) : Approaches X (𝓝 t) (X t) :=
  ⟨h.x.continuousAt,h.y.continuousAt,h.z.continuousAt⟩

theorem CoordDeriv.cubic (h : CoordDeriv X t V) (F : Form ℝ) :
    HasDerivAt (fun u => value F (X u)) (D F (X t) V) t := by
  have c (a : ℝ) := hasDerivAt_const t a
  have hz₂ := h.z.mul h.z
  have hy₂ := h.y.mul h.y
  have h₁ := ((((c F.c30).mul h.x).add ((c F.c20).mul h.z)).mul h.x).add
    ((c F.c10).mul hz₂)
  have h₂ := ((((c F.c21).mul h.x).add ((c F.c11).mul h.z)).mul h.x).add
    ((c F.c01).mul hz₂)
  have h₃ := ((c F.c12).mul h.x).add ((c F.c02).mul h.z)
  have hh := ((((h₁.mul h.x).add ((c F.c00).mul (hz₂.mul h.z))).add
    (h₂.mul h.y)).add (h₃.mul hy₂)).add ((c F.c03).mul (hy₂.mul h.y))
  convert hh using 1
  · funext u
    dsimp only [value,Pi.mul_apply,Pi.add_apply]
    ring
  dsimp only [D,dot,gradient,Pi.mul_apply,Pi.add_apply]
  ring

theorem CoordDeriv.tangent (h : CoordDeriv X t V)
    (hx : ∀ᶠ u in 𝓝 t, value F (X u)=0) : D F (X t) V=0 :=
  (h.cubic F).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hx)

theorem CoordDeriv.combine (h : CoordDeriv X t V) (R : Homogeneous)
    {a b : ℝ → ℝ} {a' b' : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    CoordDeriv (fun u => comb R (X u) (a u) (b u)) t
      (comb (comb R (X t) a' b') V 1 (b t)) := by
  constructor
  · convert (ha.mul_const R.x).add (hb.mul h.x) using 1
    · funext u
      dsimp only [comb,Pi.mul_apply,Pi.add_apply]
    dsimp only [comb]
    ring
  · convert (ha.mul_const R.y).add (hb.mul h.y) using 1
    · funext u
      dsimp only [comb,Pi.mul_apply,Pi.add_apply]
    dsimp only [comb]
    ring
  convert (ha.mul_const R.z).add (hb.mul h.z) using 1
  · funext u
    dsimp only [comb,Pi.mul_apply,Pi.add_apply]
  dsimp only [comb]
  ring

theorem CoordDeriv.secant_coefficients (h : CoordDeriv X t V) (F : Form ℝ) (R : Homogeneous) :
    DifferentiableAt ℝ (fun u => D F (X u) R) t ∧
      DifferentiableAt ℝ (fun u => -D F R (X u)) t := by
  have hx := h.x.differentiableAt
  have hy := h.y.differentiableAt
  have hz := h.z.differentiableAt
  simp only [D,dot,gradient,sq]
  constructor <;> fun_prop

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.tangentRate_of_transverse
#print axioms Orchard.ProjectiveCubic.TangentRate.scale
#print axioms Orchard.ProjectiveCubic.CoordDeriv.cubic
#print axioms Orchard.ProjectiveCubic.CoordDeriv.tangent
#print axioms Orchard.ProjectiveCubic.CoordDeriv.secant_coefficients
