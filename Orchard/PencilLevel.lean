import Orchard.PencilReflection
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A local real coordinate for the intrinsic velocity

Project from the transverse vector onto the tangent direction of
a frame. The resulting quotient has positive derivative at the
centre along every unit speed path. The quotient and its velocity
factor are independent of the representative.
-/

noncomputable section
open Filter Topology

namespace Orchard.ProjectiveCubic

open Homogeneous (det)

variable {K : Curve} {p q : Pt K} {X : ℝ → Homogeneous} {V : Homogeneous}
  {t s : ℝ}

theorem CoordDeriv.det_left (h : CoordDeriv X t V) (U R : Homogeneous) :
    HasDerivAt (fun u => det (X u) U R) (det V U R) t := by
  have hh := ((h.x.mul_const (U.y*R.z-R.y*U.z)).add
    (h.y.mul_const (R.x*U.z-U.x*R.z))).add (h.z.mul_const (U.x*R.y-R.x*U.y))
  convert hh using 1
  · funext u
    dsimp only [det,Pi.add_apply]
    ring
  dsimp only [det]
  ring

theorem CoordDeriv.det_middle (h : CoordDeriv X t V) (U R : Homogeneous) :
    HasDerivAt (fun u => det U (X u) R) (det U V R) t := by
  rw [det_flip]
  exact (h.det_left U R).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun u => det_flip U (X u) R)

namespace Frame

variable (f : Frame p)

def den (X : Homogeneous) := det X f.tangent f.transverse
def weight := f.delta * D K.F p.rep f.transverse
def level (X : Homogeneous) := f.weight * det p.rep X f.transverse / f.den X
def flux (X : Homogeneous) := f.weight * f.delta * D K.F X f.transverse / (f.den X)^2

theorem weight_ne : f.weight ≠ 0 := mul_ne_zero f.delta_ne f.transverse_ne

theorem den_rep {Y : Homogeneous} (h : Represents q Y) :
    f.den Y ≠ 0 ↔ f.den q.rep ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [den,den,det_scale_left,mul_ne_zero_iff]
  exact ⟨And.right,fun hq => ⟨hc,hq⟩⟩

theorem level_rep {Y : Homogeneous} (h : Represents q Y) :
    f.level Y = f.level q.rep := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [level,level,den,den,det_scale_left,det_flip,det_scale_left,det_flip q.rep]
  rw [← mul_div_mul_left _ (det q.rep f.tangent f.transverse) hc]
  ring

theorem flux_rep {Y : Homogeneous} (h : Represents q Y) :
    f.flux Y = f.flux q.rep := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [flux,flux,den,den,det_scale_left,D_scale,mul_pow]
  rw [← mul_div_mul_left _ ((det q.rep f.tangent f.transverse)^2) (pow_ne_zero 2 hc)]
  ring

theorem flux_self : 0 < f.flux p.rep := by
  change 0 < f.weight * f.delta * D K.F p.rep f.transverse / f.delta^2
  rw [mul_assoc]
  exact div_pos (mul_self_pos.mpr f.weight_ne) (sq_pos_of_ne_zero f.delta_ne)

theorem cross (Y Z : Homogeneous) :
    det p.rep Z f.transverse * f.den Y - det p.rep Y f.transverse * f.den Z =
      f.delta * det Y Z f.transverse := by
  dsimp only [den,delta,det]
  ring1

theorem hasDerivAt_level (h : CoordDeriv X t V) (hv : TangentRate K.F (X t) V s)
    (hd : f.den (X t) ≠ 0) :
    HasDerivAt (fun u => f.level (X u)) (s * f.flux (X t)) t := by
  have hh := ((h.det_middle p.rep f.transverse).const_mul f.weight).div
    (h.det_left f.tangent f.transverse) hd
  convert hh using 1
  · funext u
    rfl
  change s * f.flux (X t) =
    (f.weight * det p.rep V f.transverse * f.den (X t) -
      f.weight * det p.rep (X t) f.transverse * f.den V) / (f.den (X t))^2
  rw [mul_assoc,mul_assoc f.weight,← mul_sub,f.cross,hv f.transverse,flux]
  ring

theorem curve_level {x : ℝ → Pt K} (h : CurveRate x t s) (hd : f.den (x t).rep ≠ 0) :
    HasDerivAt (fun u => f.level (x u).rep) (s * f.flux (x t).rep) t := by
  obtain ⟨X,V,hx,ht,hv⟩ := h
  have he := hx.self_of_nhds
  rw [← f.flux_rep he]
  exact (f.hasDerivAt_level ht hv ((f.den_rep he).mpr hd)).congr_of_eventuallyEq
    (hx.mono fun _ hu => (f.level_rep hu).symm)

variable {ι : Type*} {l : Filter ι} {x : ι → Pt K}

theorem level_limit (h : PointLimit x l q) (hd : f.den q.rep ≠ 0) :
    Tendsto (fun i => f.level (x i).rep) l (𝓝 (f.level q.rep)) := by
  obtain ⟨Y,hy,he⟩ := h
  have hp := approaches_const (l := l) p.rep
  have ht := approaches_const (l := l) f.transverse
  have hu := approaches_const (l := l) f.tangent
  exact ((tendsto_const_nhds.mul (hp.determinant hy ht)).div
    (hy.determinant hu ht) hd).congr' (he.mono fun _ hi => f.level_rep hi)

theorem flux_limit (h : PointLimit x l q) (hd : f.den q.rep ≠ 0) :
    Tendsto (fun i => f.flux (x i).rep) l (𝓝 (f.flux q.rep)) := by
  obtain ⟨Y,hy,he⟩ := h
  have ht := approaches_const (l := l) f.transverse
  have hu := approaches_const (l := l) f.tangent
  exact ((tendsto_const_nhds.mul (hy.polar ht K.F)).div
    ((hy.determinant hu ht).pow 2) (pow_ne_zero _ hd)).congr'
    (he.mono fun _ hi => f.flux_rep hi)

end Frame
end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Frame.curve_level
#print axioms Orchard.ProjectiveCubic.Frame.level_limit
#print axioms Orchard.ProjectiveCubic.Frame.flux_limit
