import research.translation.AlgebraicArc
import Mathlib.FieldTheory.RatFunc.IntermediateField
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open Set Topology

def invSlope (p : PencilAxes K) : RatFunc ℝ :=
  PencilProfile.baseMap (p.profile.Q^2) / PencilProfile.baseMap (p.profile.P^3)

theorem slope_trans (p : PencilAxes K) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : p.profile.P.eval r ≠ 0)
    (hit : p.profile.Hits a b r) : Transcendental ℝ p.invSlope := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,hc⟩
  have n : p.profile.P ≠ 0 := fun h => hn (by rw [h,eval_zero])
  have inj := IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  have z : PencilProfile.baseMap p.profile.P ^ 3 ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ inj).mpr n)
  rw [invSlope,map_pow,map_pow,div_eq_iff z,← RatFunc.algebraMap_C] at hc
  have e : p.profile.Q^2 = C c * p.profile.P^3 := by
    apply inj
    rw [map_mul,map_pow,map_pow]
    exact hc
  have eq := congrArg (eval r) e
  rw [eval_pow,eval_mul,eval_C,eval_pow] at eq
  have u := mul_right_cancel₀ (pow_ne_zero 3 hn) (eq.symm.trans hit)
  exact p.profile.test_ne ha hb (by rw [PencilProfile.test,← u,e,sub_self])

def slopeValue (p : PencilAxes K) (q : Pt K) : ℝ :=
  (p.profile.Q.eval (p.param q.rep))^2 / (p.profile.P.eval (p.param q.rep))^3

theorem slope_realize (p : PencilAxes K) (hn : p.profile.P ≠ 0) :
    p.realize (AdjoinRoot.of _ p.invSlope) = (p.slopeValue : LocalRing K) := by
  let a := p.profile.Q^2
  let b := p.profile.P^3
  have n : b ≠ 0 := pow_ne_zero _ hn
  have u := p.unit_poly ⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr n⟩
  have bn : PencilProfile.baseMap b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr n
  rw [realize,AdjoinRoot.lift_of]
  apply u.mul_right_cancel
  change p.rat (PencilProfile.baseMap a / PencilProfile.baseMap b) * p.parameter b =
    (p.slopeValue : LocalRing K) * p.parameter b
  rw [← rat_poly,← map_mul,div_mul_cancel₀ _ bn,rat_poly,rat_poly]
  apply Germ.coe_eq.mpr
  filter_upwards [p.generic_param.eventually (finite_setOfPred_isRoot n).eventually_cofinite_notMem] with q hq
  change a.eval (p.param q.rep) = p.slopeValue q * b.eval (p.param q.rep)
  have m : b.eval (p.param q.rep) ≠ 0 := hq
  rw [show p.slopeValue q = a.eval (p.param q.rep) / b.eval (p.param q.rep) by
    simp [slopeValue,a,b],div_mul_cancel₀ _ m]

def substitute (p : PencilAxes K) : ℝ[X] →+* p.profile.FunctionField :=
  (AdjoinRoot.of _).comp (aeval p.invSlope).toRingHom

theorem substitute_inj (h : Transcendental ℝ p.invSlope) :
    Function.Injective p.substitute :=
  (AdjoinRoot.of p.profile.cubic).injective.comp (transcendental_iff_injective.mp h)

theorem substitution (p : PencilAxes K) (hn : p.profile.P ≠ 0) (Q : ℝ[X]) :
    p.realize (p.substitute Q) = ((fun q => Q.eval (p.slopeValue q)) : LocalRing K) := by
  induction Q using Polynomial.induction_on with
  | C r =>
    have e : p.substitute (C r) = p.scalar r := by
      simp [substitute,scalar,aeval_C,PencilProfile.baseMap,RatFunc.algebraMap_eq_C]
    rw [e,p.scalar_spec]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun q => (eval_C).symm
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun q => (eval_add).symm
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    rw [map_mul,map_mul,ih,show p.substitute X = AdjoinRoot.of _ p.invSlope by
      simp [substitute],slope_realize p hn]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun q => (by simp)

end Orchard.ProjectiveCubic.PencilAxes
