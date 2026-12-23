import research.translation.ArcDeterminant
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical
open Polynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Mesh

abbrev Idx := Fin 10

def powers (i : Idx) : ℕ × ℕ :=
  match i.val with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,1)
  | 3 => (2,0)
  | 4 => (1,1)
  | 5 => (0,2)
  | 6 => (3,0)
  | 7 => (2,1)
  | 8 => (1,2)
  | _ => (0,3)

def deg (i : Idx) := (powers i).1 + (powers i).2

theorem twenty : (∑ i : Idx, deg i) = 20 := by
  simp only [Idx,Fin.sum_univ_succ]
  rfl

theorem fortyfive : (∑ i : Idx, i.val) = 45 := by
  simp only [Idx,Fin.sum_univ_succ]
  rfl

def table {R : Type*} [CommRing R] (x y : Idx → R) : Matrix Idx Idx R :=
  Matrix.of fun i j => x i ^ (powers j).1 * y i ^ (powers j).2

theorem grid_det {x y : Idx → ℝ} {m : ℕ} {a b : Idx → ℤ}
    (hx : ∀ i, (m:ℝ)*x i = a i) (hy : ∀ i, (m:ℝ)*y i = b i) :
    (m:ℝ)^20 * (table x y).det = ((table a b).det:ℝ) := by
  rw [← twenty,← Finset.prod_pow_eq_pow_sum,← Matrix.det_mul_row (fun j => (m:ℝ)^deg j)]
  change _ = (Int.castRingHom ℝ) (table a b).det
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply,table,deg,pow_add,RingHom.mapMatrix_apply,Matrix.map_apply,
    Int.cast_mul,Int.cast_pow,Int.coe_castRingHom]
  rw [← hx,← hy,mul_pow,mul_pow]
  ring

theorem grid_lower {x y : Idx → ℝ} {m : ℕ} {a b : Idx → ℤ}
    (hm : 0 < m) (hx : ∀ i, (m:ℝ)*x i = a i) (hy : ∀ i, (m:ℝ)*y i = b i)
    (ne : (table x y).det ≠ 0) : 1 ≤ (m:ℝ)^20 * |(table x y).det| := by
  have z : (0:ℝ) < (m:ℝ)^20 := by positivity
  have e := grid_det hx hy
  have n : (table a b).det ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at e
    exact mul_ne_zero z.ne' ne e
  have h : (1:ℤ) ≤ |(table a b).det| := by
    have := abs_pos.mpr n
    omega
  rw [← abs_of_pos z,← abs_mul,e]
  exact_mod_cast h

/-- The analytic input is a ten-row jet on one interval. -/
theorem ten_upper {U : Set ℝ} {x y : Idx → ℝ} {w L : ℝ}
    (inj : Function.Injective x) (seg : Set.OrdConnected U)
    (sub : ∀ i, x i ∈ U) (dist : ∀ i j, |x i-x j| ≤ w)
    (F : Idx → ℕ → ℝ → ℝ) (nodes : ∀ i j, F j 0 (x i) = table x y i j)
    (jet : ∀ j k, k < 9 → ∀ u ∈ U, HasDerivAt (F j k) (F j (k+1) u) u)
    (size : ∀ j k, k ≤ 9 → ∀ u ∈ U, |F j k u| ≤ (k.factorial:ℝ) * L^k) :
    |(table x y).det| ≤ (Nat.factorial 10:ℝ) * (w*L)^45 := by
  have eq : (w*L)^45 = ∏ i : Idx, w^i.val*L^i.val := by
    rw [← fortyfive,← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow]
  rw [eq]
  apply determinant_estimate inj _ dist (fun i => L^i.val)
  intro i j
  obtain ⟨u,hu,e⟩ := diff_mvt inj seg sub i (F j)
    (fun k hk => jet j k (by omega))
  have b := size j i.val (by omega) u hu
  have v : (0:ℝ) < i.val.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [e,abs_mul,abs_of_pos v,show F j 0 ∘ x = (fun k => table x y k j) from
    funext fun k => nodes k j] at b
  exact le_of_mul_le_mul_left b v

theorem short_vanish {x y : Idx → ℝ} {m : ℕ} {a b : Idx → ℤ} {r : ℝ}
    (hm : 0 < m) (hx : ∀ i, (m:ℝ)*x i = a i) (hy : ∀ i, (m:ℝ)*y i = b i)
    (upper : |(table x y).det| ≤ (Nat.factorial 10:ℝ) * r^45)
    (short : (m:ℝ)^20 * ((Nat.factorial 10:ℝ)*r^45) < 1) :
    (table x y).det = 0 := by
  by_contra ne
  exact short.not_ge ((grid_lower hm hx hy ne).trans (mul_le_mul_of_nonneg_left upper (by positivity)))

theorem strict_exponent : (20:ℚ)/45 = 4/9 ∧ (4:ℚ)/9 < 1/2 := by norm_num

end Orchard.RealRows.TheoremC.Spectrum.Mesh
