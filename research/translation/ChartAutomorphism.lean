import research.translation.ChartReflection
import research.translation.ShiftIdeal
import Orchard.ClosedCoset

noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}


open Topology

def move (p : PencilAxes K) (o a : Pt K) :=
  (p.reflect o).trans (p.reflect a)

theorem move_spec (p : PencilAxes K) (o a : Pt K) (k : p.profile.FunctionField)
    {f : Pt K → ℝ} (hf : p.realize k = (f : LocalRing K)) :
    p.realize (p.move o a k) = ((fun x => f (plus o x a)) : LocalRing K) := by
  rw [move,RingEquiv.trans_apply,reflect_spec,reflect_spec,hf]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun x => congrArg f (congrArg (star o) (star_comm a x)))

theorem move_zero (p : PencilAxes K) (o : Pt K) (k : p.profile.FunctionField) :
    p.move o o k = k := by
  apply p.realize_injective
  rw [move,RingEquiv.trans_apply,reflect_spec,reflect_spec,reflect_twice]

theorem move_add (p : PencilAxes K) (o a b : Pt K) (k : p.profile.FunctionField) :
    p.move o a (p.move o b k) = p.move o (plus o a b) k := by
  apply p.realize_injective
  obtain ⟨f,hf⟩ : ∃ f : Pt K → ℝ, p.realize k = (f : LocalRing K) :=
    Germ.inductionOn (p.realize k) fun f => ⟨f,rfl⟩
  rw [p.move_spec _ _ _ (p.move_spec o b k hf),p.move_spec _ _ _ hf]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun x => congrArg f (plus_assoc (medial K) o x a b))

def scalar (p : PencilAxes K) : ℝ →+* p.profile.FunctionField :=
  (AdjoinRoot.of _).comp (PencilProfile.baseMap.comp C)

theorem scalar_spec (p : PencilAxes K) (r : ℝ) :
    p.realize (p.scalar r) = ((fun _ : Pt K => r) : LocalRing K) := by
  change p.realize (AdjoinRoot.of _ (PencilProfile.baseMap (C r))) = _
  rw [realize,AdjoinRoot.lift_of,rat_poly]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun x => eval_C

theorem move_scalar (p : PencilAxes K) (o a : Pt K) (r : ℝ) :
    (p.move o a).symm (p.scalar r) = p.scalar r := by
  apply (p.move o a).symm_apply_eq.mpr
  apply p.realize_injective
  rw [p.move_spec o a _ (p.scalar_spec r),p.scalar_spec]

theorem periodic_move (p : PencilAxes K) (o : Pt K) {B : Finset (Pt K)}
    (cl : GridClosed B) {a b : Pt K} (ha : a ∈ B) (hb : b ∈ B) :
    ∀ F : Polynomial p.profile.FunctionField,
      (mapEquiv ((p.move o a).symm.trans (p.move o b)))^[B.card] F = F := by
  let _ := asGroup o (medial K)
  have closed : CompletionClosed (star o o) B := by
    intro x hx y hy
    rw [completion]
    exact cl _ hx _ hy
  let σ := (p.move o a).symm.trans (p.move o b)
  have step (u) : σ u = p.move o (b-a) u := by
    have e : (p.move o a).symm u = p.move o (-a) u := by
      apply (p.move o a).symm_apply_eq.mpr
      rw [move_add]
      change u = p.move o (a + -a) u
      rw [add_neg_cancel]
      exact (p.move_zero o u).symm
    rw [show σ u = p.move o b ((p.move o a).symm u) from rfl,e,move_add,sub_eq_add_neg]
    rfl
  intro F
  have eq (m j : ℕ) : ((mapEquiv σ)^[m] F).coeff j =
      p.move o (m • (b-a)) (F.coeff j) := by
    induction m with
    | zero =>
      rw [Function.iterate_zero_apply,zero_smul]
      exact (p.move_zero o _).symm
    | succ m ih =>
      rw [Function.iterate_succ_apply',mapEquiv_apply,coeff_map,ih]
      change σ _ = _
      rw [step,move_add,succ_nsmul']
      rfl
  ext j
  rw [eq,closed.card_nsmul_sub hb ha]
  exact p.move_zero o _

end Orchard.ProjectiveCubic.PencilAxes
