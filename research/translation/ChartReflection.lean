import research.translation.RationalChart
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

structure VecReg (p : PencilAxes K) (w : Pt K → Homogeneous) : Prop where
  x : p.Reg fun r => (w r).x
  y : p.Reg fun r => (w r).y
  z : p.Reg fun r => (w r).z

variable {w : Pt K → Homogeneous}

macro "coord_closed" : tactic =>
  `(tactic| repeat' (first | assumption | with_reducible apply Reg.const | with_reducible apply Reg.sub | with_reducible apply Reg.div | with_reducible apply Reg.add | with_reducible apply Reg.mul | with_reducible apply Reg.neg | with_reducible apply Reg.pow))

set_option maxHeartbeats 800000 in
theorem VecReg.sec (h : p.VecReg w) (a : Pt K) :
    p.VecReg fun r => secant K.F a.rep (w r) := by
  obtain ⟨hx,hy,hz⟩ := h
  have c : p.Reg fun r => D K.F a.rep (w r) := by
    dsimp only [D,dot]
    coord_closed
  have d : p.Reg fun r => D K.F (w r) a.rep := by
    dsimp only [D,dot,gradient]
    coord_closed
  constructor <;> dsimp only [secant,comb] <;> coord_closed

theorem VecReg.param (h : p.VecReg w) : p.Reg fun r => p.param (w r) := by
  obtain ⟨hx,hy,hz⟩ := h
  dsimp only [PencilAxes.param,den,det]
  coord_closed

theorem VecReg.slot (h : p.VecReg w) : p.Reg fun r => p.slotCoord (w r) := by
  have e := h.param.eval p.polynomial.quad
  obtain ⟨hx,hy,hz⟩ := h
  dsimp only [slotCoord,PencilPolynomial.center,radial,den,det]
  coord_closed

def genericSite (p : PencilAxes K) (r : Pt K) :=
  p.loc (p.param r.rep) (p.slotCoord r.rep)

theorem generic_reg (p : PencilAxes K) : p.VecReg p.genericSite := by
  have t := Reg.arg p
  have s := Reg.ord p
  have e := Reg.poly p p.polynomial.quad
  constructor <;> dsimp only [genericSite,loc,slot,axis,raw,comb] <;> coord_closed

theorem scaled_coords (p : PencilAxes K) {q : Pt K} {W : Homogeneous}
    (h : Represents q W) :
    p.param W = p.param q.rep ∧ p.slotCoord W = p.slotCoord q.rep := by
  obtain ⟨c,hc,rfl⟩ := h
  have e : p.param (q.rep.scale c) = p.param q.rep := by
    rw [param,param,den,den,det_scale_left,det_flip,det_scale_left,det_flip q.rep,mul_neg,neg_neg,
      mul_div_mul_left _ _ hc]
  exact ⟨e,by rw [slotCoord,slotCoord,e,radial,radial,den,den,det_scale_left,det_scale_right,
    mul_div_mul_left _ _ hc]⟩

def reflectGerm (a : Pt K) := pull (star_injective a).tendsto_cofinite

theorem reflect_closed (p : PencilAxes K) (a : Pt K) (k : p.profile.FunctionField) :
    ∃ z, p.realize z = reflectGerm a (p.realize k) := by
  have h := p.generic_reg.sec a
  apply closed_pull
  · apply h.param.congr
    filter_upwards [p.generic_den,eventually_cofinite_ne a] with r hr ne
    exact (p.scaled_coords (represents_secant ne.symm (p.representation r hr))).1
  apply h.slot.congr
  filter_upwards [p.generic_den,eventually_cofinite_ne a] with r hr ne
  exact (p.scaled_coords (represents_secant ne.symm (p.representation r hr))).2

theorem reflect_twice (a : Pt K) (x : LocalRing K) :
    reflectGerm a (reflectGerm a x) = x := by
  induction x using Germ.inductionOn with
  | _ f =>
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun r => congrArg f (star_star a r))

def reflect (p : PencilAxes K) (a : Pt K) : p.profile.FunctionField ≃+* p.profile.FunctionField :=
  let f := fun k => Classical.choose (p.reflect_closed a k)
  have spec : ∀ k, p.realize (f k) = reflectGerm a (p.realize k) :=
    fun k => Classical.choose_spec (p.reflect_closed a k)
  have inv : Function.Involutive f := fun k => p.realize_injective (by rw [spec,spec,reflect_twice])
  { toFun := f
    invFun := f
    left_inv := inv
    right_inv := inv
    map_add' := fun x y => p.realize_injective (by rw [spec,map_add,map_add,map_add,spec,spec])
    map_mul' := fun x y => p.realize_injective (by rw [spec,map_mul,map_mul,map_mul,spec,spec]) }

theorem reflect_spec (p : PencilAxes K) (a : Pt K) (k : p.profile.FunctionField) :
    p.realize (p.reflect a k) = reflectGerm a (p.realize k) :=
  Classical.choose_spec (p.reflect_closed a k)

end Orchard.ProjectiveCubic.PencilAxes
