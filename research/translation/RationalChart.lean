import research.translation.PencilGerm
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

def Reg (p : PencilAxes K) (f : Pt K → ℝ) : Prop :=
  ∃ y, p.realize y = (f : LocalRing K)

namespace Reg
variable {f g : Pt K → ℝ}

theorem congr (a : p.Reg f) (h : f =ᶠ[cofinite] g) : p.Reg g := by
  obtain ⟨y,e⟩ := a
  exact ⟨y,e.trans h.germ_eq⟩

theorem add (a : p.Reg f) (b : p.Reg g) : p.Reg (fun x => f x + g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u+v,by rw [map_add,hu,hv]; rfl⟩

theorem sub (a : p.Reg f) (b : p.Reg g) : p.Reg (fun x => f x - g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u-v,by rw [map_sub,hu,hv]; rfl⟩

theorem mul (a : p.Reg f) (b : p.Reg g) : p.Reg (fun x => f x * g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u*v,by rw [map_mul,hu,hv]; rfl⟩

theorem neg (a : p.Reg f) : p.Reg (fun x => -f x) := by
  obtain ⟨u,hu⟩ := a
  exact ⟨-u,by rw [map_neg,hu]; rfl⟩

theorem div (a : p.Reg f) (b : p.Reg g) : p.Reg (fun x => f x / g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨u/v,?_⟩
  by_cases n : v = 0
  · rw [n,map_zero] at hv
    rw [n,div_zero,map_zero]
    have z := Germ.coe_eq.mp (show (g : LocalRing K) = (fun _ : Pt K => (0:ℝ)) from hv.symm)
    apply Germ.coe_eq.mpr
    filter_upwards [z] with x e
    simp [e]
  induction h : p.realize (u/v) using Germ.inductionOn with
  | _ q =>
    have eq : ((fun x => q x*g x : Pt K → ℝ) : LocalRing K) = (f : LocalRing K) := by
      change (q : LocalRing K)*(g : LocalRing K) = _
      rw [← h,← hv,← map_mul,div_mul_cancel₀ _ n,hu]
    have unit : ∀ᶠ x in cofinite, g x ≠ 0 := by
      induction j : p.realize v⁻¹ using Germ.inductionOn with
      | _ r =>
        have e : ((fun x => g x*r x : Pt K → ℝ) : LocalRing K) = (fun _ : Pt K => (1:ℝ)) := by
          change (g : LocalRing K)*(r : LocalRing K) = 1
          rw [← j,← hv,← map_mul,mul_inv_cancel₀ n,map_one]
        filter_upwards [Germ.coe_eq.mp e] with x a
        exact left_ne_zero_of_mul (a ▸ one_ne_zero)
    apply Germ.coe_eq.mpr
    filter_upwards [Germ.coe_eq.mp eq,unit] with x e nx
    exact (eq_div_iff nx).mpr e

theorem poly (p : PencilAxes K) (q : ℝ[X]) : p.Reg fun x => q.eval (p.param x.rep) := by
  refine ⟨AdjoinRoot.of _ (PencilProfile.baseMap q),?_⟩
  rw [realize,AdjoinRoot.lift_of,rat_poly]
  rfl

theorem const (p : PencilAxes K) (c : ℝ) : p.Reg fun _ => c := by simpa using poly p (C c)
theorem arg (p : PencilAxes K) : p.Reg fun x => p.param x.rep := by simpa using poly p X
theorem ord (p : PencilAxes K) : p.Reg fun x => p.slotCoord x.rep :=
  ⟨AdjoinRoot.root _,AdjoinRoot.lift_root p.germ_zero⟩

theorem pow (a : p.Reg f) (n : ℕ) : p.Reg (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const p 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem eval (a : p.Reg f) (q : ℝ[X]) : p.Reg fun x => q.eval (f x) := by
  induction q using Polynomial.induction_on' with
  | add u v hu hv => simpa only [eval_add] using hu.add hv
  | monomial n c => simpa only [eval_monomial] using (const p c).mul (a.pow n)
end Reg

def pull {α : Type*} {l : Filter α} {f : α → Pt K} (h : Tendsto f l cofinite) :
    LocalRing K →+* Germ l ℝ where
  toFun z := z.compTendsto f h
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

theorem closed_pull {e : Pt K → Pt K} (he : Tendsto e cofinite cofinite)
    (t : p.Reg fun x => p.param (e x).rep) (s : p.Reg fun x => p.slotCoord (e x).rep)
    (k : p.profile.FunctionField) : ∃ z, p.realize z = pull he (p.realize k) := by
  have rat (r : RatFunc ℝ) : ∃ z, p.realize z = pull he (p.rat r) := by
    induction r using RatFunc.induction_on with
    | _ a b n =>
      have eq : p.rat (PencilProfile.baseMap a / PencilProfile.baseMap b) =
          ((fun x : Pt K => a.eval (p.param x.rep)/b.eval (p.param x.rep)) : LocalRing K) := by
        have u := p.unit_poly ⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr n⟩
        have bn : PencilProfile.baseMap b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr n
        apply u.mul_right_cancel
        change _ * p.parameter b = _ * p.parameter b
        rw [← rat_poly,← map_mul,div_mul_cancel₀ _ bn,rat_poly,rat_poly]
        apply Germ.coe_eq.mpr
        filter_upwards [p.generic_param.eventually (finite_setOfPred_isRoot n).eventually_cofinite_notMem] with x hx
        exact (div_mul_cancel₀ _ (show b.eval (p.param x.rep) ≠ 0 from hx)).symm
      rw [eq]
      exact (t.eval a).div (t.eval b)
  induction k using AdjoinRoot.induction_on with
  | _ q =>
    rw [realize,AdjoinRoot.lift_mk]
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,by rw [map_add,hu,hv,eval₂_add,map_add]⟩
    | monomial n c =>
      obtain ⟨u,hu⟩ := rat c
      obtain ⟨v,hv⟩ := s
      refine ⟨u*v^n,?_⟩
      rw [map_mul,map_pow,eval₂_monomial,map_mul,map_pow]
      change p.realize u * p.realize v ^ n = _
      rw [hu,hv]
      rfl

end Orchard.ProjectiveCubic.PencilAxes
