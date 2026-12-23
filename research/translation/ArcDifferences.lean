import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
noncomputable section
open scoped Classical
open Polynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Mesh

variable {n : ℕ} {U : Set ℝ}

/-- One zero strictly between consecutive points, in disjoint gaps. -/
theorem rolle_step {s : Finset ℝ} (hs : s.Nonempty) (seg : Set.OrdConnected U)
    (sub : ∀ x ∈ s, x ∈ U) {f g : ℝ → ℝ} (h : ∀ x ∈ U, HasDerivAt f (g x) x)
    (zero : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, t.card + 1 = s.card ∧ (∀ x ∈ t, x ∈ U) ∧ ∀ x ∈ t, g x = 0 := by
  let m := s.max' hs
  let S := s.erase m
  have step (x : ℝ) (hx : x ∈ S) :
      ∃ z ∈ U, g z = 0 ∧ x < z ∧ ∀ y ∈ s, x < y → z < y := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    let T := s.filter (x < ·)
    have ht : T.Nonempty := ⟨m,mem_filter.mpr ⟨s.max'_mem hs,(s.le_max' _ mem).lt_of_ne ne⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp (T.min'_mem ht)
    have v := seg.out (sub _ mem) (sub _ a)
    obtain ⟨z,i,e⟩ := exists_hasDerivAt_eq_zero (f' := g) b
      (fun u hu => (h u (v hu)).continuousAt.continuousWithinAt)
      ((zero _ mem).trans (zero _ a).symm) (fun u hu => h u (v (Set.Ioo_subset_Icc_self hu)))
    exact ⟨z,v (Set.Ioo_subset_Icc_self i),e,i.1,fun y hy l =>
      i.2.trans_le (T.min'_le _ (mem_filter.mpr ⟨hy,l⟩))⟩
  choose! z hz hg hl hu using step
  have inj : Set.InjOn z ↑S := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with a|a|a
    · exact ((hu x hx y (mem_erase.mp hy).2 a).trans (hl y hy)).ne eq |>.elim
    · exact a
    exact ((hu y hy x (mem_erase.mp hx).2 a).trans (hl x hx)).ne eq.symm |>.elim
  refine ⟨S.image z,by rw [card_image_of_injOn inj]; exact card_erase_add_one (s.max'_mem hs),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hz y hy
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hg y hy

theorem nodal (seg : Set.OrdConnected U) (s : Finset ℝ) (card : s.card = n+1)
    (sub : ∀ x ∈ s, x ∈ U) (F : ℕ → ℝ → ℝ)
    (h : ∀ i < n, ∀ x ∈ U, HasDerivAt (F i) (F (i+1) x) x)
    (p : ℝ[X]) (d : p.natDegree ≤ n) (matchAt : ∀ x ∈ s, F 0 x = p.eval x) :
    ∃ x ∈ U, F n x = n.factorial * p.coeff n := by
  induction n generalizing s F p with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    refine ⟨x,sub x hx,?_⟩
    have e : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [matchAt x hx]
    conv_lhs => rw [e,eval_C]
    simp
  | succ n ih =>
    obtain ⟨t,k,u,z⟩ := rolle_step (s := s) (card_pos.mp (by omega)) seg sub
      (f := fun x => F 0 x - p.eval x) (g := fun x => F 1 x - (derivative p).eval x)
      (fun x hx => (h 0 (by omega) x hx).sub (p.hasDerivAt x))
      (fun x hx => sub_eq_zero.mpr (matchAt x hx))
    obtain ⟨x,hx,e⟩ := ih t (by omega) u (fun i => F (i+1))
      (fun i hi => h _ (by omega)) (derivative p) (by rw [natDegree_derivative]; omega)
      (fun y hy => sub_eq_zero.mp (z y hy))
    refine ⟨x,hx,?_⟩
    rw [coeff_derivative] at e
    rw [e,Nat.factorial_succ]
    push_cast
    ring

def diff (x : Fin n → ℝ) (i : Fin n) (f : Fin n → ℝ) :=
  (Lagrange.interpolate (Iic i) x f).coeff i.val

theorem diff_mvt {x : Fin n → ℝ} (inj : Function.Injective x) (seg : Set.OrdConnected U)
    (sub : ∀ i, x i ∈ U) (i : Fin n) (F : ℕ → ℝ → ℝ)
    (h : ∀ k < i.val, ∀ u ∈ U, HasDerivAt (F k) (F (k+1) u) u) :
    ∃ u ∈ U, F i.val u = i.val.factorial * diff x i (F 0 ∘ x) := by
  apply nodal seg ((Iic i).image x) (by rw [card_image_of_injective _ inj,Fin.card_Iic]) _ F h
  · have d := Lagrange.degree_interpolate_lt (F 0 ∘ x) (inj.injOn (s := ↑(Iic i)))
    rw [Fin.card_Iic] at d
    by_cases e : Lagrange.interpolate (Iic i) x (F 0 ∘ x) = 0
    · simp [e]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr d)
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact (Lagrange.eval_interpolate_at_node (F 0 ∘ x) inj.injOn hj).symm
  intro u hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact sub j

end Orchard.RealRows.TheoremC.Spectrum.Mesh
