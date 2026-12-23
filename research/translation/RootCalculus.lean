import research.translation.OrbitCuts
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
namespace Family
variable {ι : Type} {W : Family ι} {f g : Fn ι}

open Polynomial

def D (W : Family ι) (f g : Fn ι) := ∀ i t, t ∈ W.dom i → HasDerivAt (f i) (g i t) t
def NZ (W : Family ι) (f : Fn ι) := ∀ i t, t ∈ W.dom i → f i t ≠ 0
def K (a : ι → ℝ) : Fn ι := fun i _ => a i
def V (a : ι → ℝ[X]) : Fn ι := fun i t => (a i).eval t

inductive Rat (W : Family ι) : Fn ι → Prop
  | const (a) : Rat W (K a)
  | poly (a : ι → ℝ[X]) (n : ℕ) (h : ∀ i, (a i).natDegree ≤ n) : Rat W (V a)
  | root (j : Three) : Rat W (W.root j)
  | add {f g : Fn ι} : Rat W f → Rat W g → Rat W (f+g)
  | sub {f g : Fn ι} : Rat W f → Rat W g → Rat W (f-g)
  | mul {f g : Fn ι} : Rat W f → Rat W g → Rat W (f*g)
  | div {f g : Fn ι} : Rat W f → Rat W g → W.NZ g → Rat W (f/g)

theorem roots_simple (W : Family ι) (j : Three) (i : ι) :
    ContinuousOn (W.root j i) (W.dom i) ∧ ∀ t ∈ W.dom i,
      (W.p i).value t (W.root j i t) = 0 ∧
      (W.root j i t)^2-(W.p i).P.eval t ≠ 0 := by
  have vis (t) (h : t ∈ W.dom i) := PencilProfile.visible_of_pos (W.pos i t h)
  have k (t) (h : t ∈ W.dom i) := (vis t h).strict (W.pos i t h)
  fin_cases j
  · exact ⟨PencilProfile.lower_cont vis,fun t h => ⟨(k t h).left,(k t h).simple.1⟩⟩
  · exact ⟨PencilProfile.middle_cont vis,fun t h => ⟨(k t h).middle,(k t h).simple.2.1⟩⟩
  exact ⟨PencilProfile.upper_cont vis,fun t h => ⟨(k t h).right,(k t h).simple.2.2⟩⟩

theorem Rat.P (W : Family ι) : W.Rat (V fun i => (W.p i).P) :=
  .poly _ 2 fun i => (W.p i).degreeP

theorem Rat.zero (W : Family ι) : W.Rat 0 := .const (fun _ => 0)

theorem Rat.pow (h : W.Rat f) (n : ℕ) : W.Rat (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .const (fun _ => 1)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem root_diff (W : Family ι) (j : Three) : ∃ g, W.Rat g ∧ W.D (W.root j) g := by
  let r := W.root j
  let a := fun i => (W.p i).P
  let b := fun i => (W.p i).Q
  let k := K (fun _ : ι => (3:ℝ))
  have R : W.Rat r := .root _
  have c : W.Rat k := .const _
  have A : W.Rat (V fun i => derivative (a i)) :=
    .poly _ 2 fun i => by rw [natDegree_derivative]; exact (Nat.sub_le _ _).trans (W.p i).degreeP
  have B : W.Rat (V fun i => derivative (b i)) :=
    .poly _ 3 fun i => by rw [natDegree_derivative]; exact (Nat.sub_le _ _).trans (W.p i).degreeQ
  refine ⟨_,(((c.mul A).mul R).sub B).div (c.mul ((R.pow 2).sub (Rat.P W)))
    (fun i t h => mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) ((W.roots_simple j i).2 t h).2),?_⟩
  intro i t ht
  have ev : ∀ᶠ u in 𝓝 t, u ∈ W.dom i := isOpen_Ioo.mem_nhds ht
  obtain ⟨con,s⟩ := W.roots_simple j i
  have n := (s t ht).2
  have d := (PencilProfile.simple_deriv (con.continuousAt (isOpen_Ioo.mem_nhds ht))
    (ev.mono fun u e => (s u e).1) n).hasDerivAt
  have h := (((d.pow 3).sub ((((a i).hasDerivAt t).const_mul 3).mul d)).add
    ((b i).hasDerivAt t))
  have e := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (ev.mono fun u e => (s u e).1))
  convert d using 1
  change (3*(derivative (a i)).eval t * W.root j i t - (derivative (b i)).eval t) /
    (3*((W.root j i t)^2 - (W.p i).P.eval t)) = _
  rw [div_eq_iff (mul_ne_zero (by norm_num) n)]
  norm_num [a,b] at e ⊢
  linear_combination -e

theorem Rat.diff (r : W.Rat f) : ∃ g, W.Rat g ∧ W.D f g := by
  induction r with
  | const a => exact ⟨0,Rat.zero W,fun _ _ _ => hasDerivAt_const _ _⟩
  | poly a n h => exact ⟨_,.poly (fun i => derivative (a i)) n
      (fun i => by rw [natDegree_derivative];exact (Nat.sub_le _ _).trans (h i)),
      fun i t _ => (a i).hasDerivAt t⟩
  | root j => exact W.root_diff j
  | add _ _ u v =>
    obtain ⟨_,a,b⟩ := u
    obtain ⟨_,c,d⟩ := v
    exact ⟨_,a.add c,fun i t h => (b _ _ h).add (d _ _ h)⟩
  | sub _ _ u v =>
    obtain ⟨_,a,b⟩ := u
    obtain ⟨_,c,d⟩ := v
    exact ⟨_,a.sub c,fun i t h => (b _ _ h).sub (d _ _ h)⟩
  | mul r s u v =>
    obtain ⟨_,a,b⟩ := u
    obtain ⟨_,c,d⟩ := v
    exact ⟨_,(a.mul s).add (r.mul c),fun i t h => (b _ _ h).mul (d _ _ h)⟩
  | div r s m u v =>
    obtain ⟨_,a,b⟩ := u
    obtain ⟨_,c,d⟩ := v
    exact ⟨_,((a.mul s).sub (r.mul c)).div (s.pow 2)
      (fun i t h => pow_ne_zero 2 (m i t h)),fun i t h => (b _ _ h).div (d _ _ h) (m i t h)⟩

end Family
end Orchard.ZeroCount
