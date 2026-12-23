import research.translation.PencilField
import Orchard.PencilCut
import Mathlib.Order.Filter.Germ.Basic

noncomputable section
open scoped Classical nonZeroDivisors
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} (p : PencilAxes K)

abbrev LocalRing (K : Curve) := Germ (cofinite : Filter (Pt K)) ℝ
abbrev ground (K : Curve) : ℝ →+* LocalRing K :=
  (Germ.coeRingHom cofinite).comp (Pi.constRingHom _ ℝ)

theorem few {L M : Homogeneous} (ind : Independent L M) :
    ∀ᶠ r : Pt K in cofinite, det L M r.rep ≠ 0 := by
  let S := {r : Pt K | det L M r.rep = 0}
  have fin : S.Finite := by
    by_cases h : S.Subsingleton
    · exact h.finite
    obtain ⟨a,ha,b,hb,n⟩ := Set.not_subsingleton_iff.mp h
    apply (((Set.finite_singleton (star a b)).insert b).insert a).subset
    intro c hc
    by_cases e : a = c
    · exact Or.inl e.symm
    by_cases f : b = c
    · exact Or.inr (Or.inl f.symm)
    have u := (star_collinear n e f).mpr
      ((ind.same_line (Pt.independent n) ha hb _).mpr hc)
    simp [u]
  exact fin.eventually_cofinite_notMem

theorem generic_den : ∀ᶠ r : Pt K in cofinite, p.den r.rep ≠ 0 := by
  have hi : Independent p.V p.E := ⟨p.U,by rw [← det_cycle]; exact p.base⟩
  filter_upwards [few (K := K) hi] with r hr
  rw [den,det_cycle]; exact hr

theorem generic_param : Tendsto (fun r : Pt K => p.param r.rep) cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro t
  rw [eventually_map]
  have hi : Independent (p.axis t) p.E := by
    refine ⟨p.V,?_⟩
    rw [axis,det_comb,det_repeat_outer,mul_zero,add_zero,one_mul,det_cycle,det_flip,← det_cycle]
    exact neg_ne_zero.mpr p.base
  filter_upwards [few (K := K) hi,p.generic_den] with r hr hn
  intro eq
  have e := (div_eq_iff hn).mp eq
  apply hr
  unfold den at e
  rw [axis,det_comb]
  dsimp only [det] at e ⊢
  linear_combination -e

def parameter : ℝ[X] →+* LocalRing K :=
  (Germ.coeRingHom cofinite).comp
    (RingHom.pi fun r : Pt K => evalRingHom (p.param r.rep))

theorem unit_poly (q : ℝ[X]⁰) : IsUnit (p.parameter q) := by
  let f := fun r : Pt K => (q:ℝ[X]).eval (p.param r.rep)
  change IsUnit (f : LocalRing K)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(fun r => (f r)⁻¹ : Pt K → ℝ),?_⟩
  change ((fun r => f r * (f r)⁻¹ : Pt K → ℝ) : LocalRing K) = (fun _ : Pt K => (1:ℝ))
  apply Germ.coe_eq.mpr
  filter_upwards [p.generic_param.eventually (finite_setOfPred_isRoot
    (nonZeroDivisors.ne_zero q.property)).eventually_cofinite_notMem] with r hr
  exact mul_inv_cancel₀ (show f r ≠ 0 from hr)

def rat : RatFunc ℝ →+* LocalRing K := IsLocalization.lift p.unit_poly

theorem rat_poly (q : ℝ[X]) : p.rat (PencilProfile.baseMap q) = p.parameter q :=
  IsLocalization.lift_eq p.unit_poly q

def ordinate : LocalRing K := fun r : Pt K => p.slotCoord r.rep

theorem germ_zero : p.profile.cubic.eval₂ p.rat p.ordinate = 0 := by
  rw [PencilProfile.cubic,eval₂_add,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_X,
    eval₂_C,eval₂_C,eval₂_ofNat,rat_poly,rat_poly]
  change ((fun r : Pt K => p.profile.value (p.param r.rep) (p.slotCoord r.rep)) :
    LocalRing K) = (fun _ : Pt K => (0:ℝ))
  apply Germ.coe_eq.mpr
  filter_upwards [p.generic_den] with r hr
  obtain ⟨a,_,he⟩ := p.representation r hr
  apply p.loc_zero.mp
  rw [he,value_scale,r.zero,mul_zero]

def realize : p.profile.FunctionField →+* LocalRing K :=
  AdjoinRoot.lift p.rat p.ordinate p.germ_zero

theorem realize_injective : Function.Injective p.realize := by
  let _ := infinite_points K
  exact p.realize.injective
end Orchard.ProjectiveCubic.PencilAxes
