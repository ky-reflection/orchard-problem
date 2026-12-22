import Orchard.Dual
import Orchard.Projection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Two elementary facts about real moments

An affine moment of degree d which vanishes for all linear forms
through each of more than d distinct real points vanishes identically.
First translate a form separating the points, then perturb an arbitrary
form along a separating direction. Differentiating the resulting
one-variable polynomial removes one degree while absorbing an
arbitrary affine linear factor in the weights.
-/

noncomputable section
open scoped Classical
open Finset Polynomial

namespace Orchard.Small
open Dual

def moment (I : Finset Point) (w : Point → ℝ) (d : ℕ) (x : V) :=
  ∑ p ∈ I, w p * (Dual.val p x)^d

def momentLine (I : Finset Point) (w : Point → ℝ) (d : ℕ) (x y : V) : ℝ[X] :=
  ∑ p ∈ I, C (w p) * (C (Dual.val p x) + X * C (Dual.val p y))^d

variable {I B : Finset Point} {w : Point → ℝ} {d : ℕ} {x y : V}

theorem momentLine_eval (I : Finset Point) (w : Point → ℝ) (d : ℕ) (x y : V) (t : ℝ) :
    (momentLine I w d x y).eval t = moment I w d (mix x y 1 t) := by
  simp only [momentLine,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_X,
    moment,val_mix,one_mul]

theorem momentLine_degree (I : Finset Point) (w : Point → ℝ) (d : ℕ) (x y : V) :
    (momentLine I w d x y).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  have he : (C (Dual.val p x) + X * C (Dual.val p y)).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,natDegree_pow]
  exact (Nat.mul_le_mul_left d he).trans (by simp)

theorem moment_of_separating (hd : d < B.card)
    (hz : ∀ b ∈ B, ∀ z : V, Dual.val b z = 0 → moment I w d z = 0)
    (hx : Set.InjOn (fun b => Dual.val b x) ↑B) :
    moment I w d x = 0 := by
  let y : V := ⟨0,0,1⟩
  let u (b : ↥B) := -Dual.val b.val x
  have hi : Function.Injective u :=
    fun a b he => Subtype.ext (hx a.prop b.prop (neg_injective he))
  have hp : momentLine I w d x y = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro b
      rw [momentLine_eval]
      apply hz b.val b.prop
      rw [val_mix]
      simp [u,Dual.val,y]
    rw [Fintype.card_coe]
    exact (momentLine_degree _ _ _ _ _).trans_lt hd
  have hh := momentLine_eval I w d x y 0
  rw [hp,eval_zero,show mix x y 1 0 = x by simp [mix]] at hh
  exact hh.symm

theorem moment_of_planes (hd : d < B.card)
    (hz : ∀ b ∈ B, ∀ z : V, Dual.val b z = 0 → moment I w d z = 0)
    (x : V) : moment I w d x = 0 := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨u,hu⟩ := Projection.separating B
  let y : V := ⟨1,u,0⟩
  have hi : Set.InjOn (fun b => Dual.val b y) ↑B := by
    intro a ha b hb e
    apply hu ha hb
    simpa only [Dual.val,y,mul_one,add_zero,Projection.coord,mul_comm u] using e
  let bad (z : ↥B × ↥B) :=
    (Dual.val z.2.val x - Dual.val z.1.val x) / (Dual.val z.1.val y - Dual.val z.2.val y)
  have hp : momentLine I w d x y = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.finite_range bad).infinite_compl.mono
    intro t ht
    change (momentLine I w d x y).eval t = 0
    rw [momentLine_eval]
    apply moment_of_separating hd hz
    intro a ha b hb e
    by_contra h
    have hn : Dual.val a y ≠ Dual.val b y := fun e => h (hi ha hb e)
    simp only [val_mix] at e
    exact ht ⟨(⟨a,ha⟩,⟨b,hb⟩),(div_eq_iff (sub_ne_zero.mpr hn)).mpr (by linarith)⟩
  have hh := momentLine_eval I w d x y 0
  rw [hp,eval_zero,show mix x y 1 0 = x by simp [mix]] at hh
  exact hh.symm

theorem moment_step (h : ∀ x, moment I w (d+1) x = 0) (y x : V) :
    moment I (fun p => w p * Dual.val p y) d x = 0 := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have hp : momentLine I w (d+1) x y = 0 := by
    apply zero_of_eval_zero
    intro t
    rw [momentLine_eval,h]
  have he := congrArg (fun P : ℝ[X] => (derivative P).eval 0) hp
  simp only [momentLine,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,
    derivative_pow_succ,map_add,derivative_X,one_mul,mul_zero,add_zero,
    eval_finsetSum,eval_mul,eval_add,eval_pow,eval_C,eval_X,map_zero,eval_zero] at he
  have hn : (d : ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_zero,moment,mul_sum]
  refine Eq.trans (sum_congr rfl ?_) he
  intro p _
  ring

end Orchard.Small

#print axioms Orchard.Small.moment_of_planes
#print axioms Orchard.Small.moment_step
