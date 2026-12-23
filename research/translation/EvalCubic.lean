import Orchard.RealRows
import Orchard.CubicLine
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# 10D Coefficient Space and Evaluation Vectors for Real Cubics

Identifies `OrchardPlane.Form ℝ` with coefficient vectors `Fin 10 → ℝ` and
defines the 10-dimensional evaluation vector `evalVec p` of an affine point
`p : Point` so that `dotProduct (formCoeffs F) (evalVec p) = F.value p.1 p.2`.

Provides:
- Coefficient-vector ↔ polynomial-function equivalence over `ℝ`.
- Rank-nullity existence of a non-proportional annihilating form for `< 9` points.
- Rank-1 kernel uniqueness from `9` linearly independent evaluation vectors.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

open OrchardPlane (Form)

/-- The 10 real coefficients of an `OrchardPlane.Form ℝ`, in struct field order. -/
def formCoeffs (F : Form ℝ) : Fin 10 → ℝ
  | 0 => F.c30
  | 1 => F.c21
  | 2 => F.c12
  | 3 => F.c03
  | 4 => F.c20
  | 5 => F.c11
  | 6 => F.c02
  | 7 => F.c10
  | 8 => F.c01
  | 9 => F.c00

/-- Construct an `OrchardPlane.Form ℝ` from a 10-coordinate coefficient vector. -/
def ofCoeffs (c : Fin 10 → ℝ) : Form ℝ :=
  ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9⟩

/-- The 10-dimensional affine cubic monomial evaluation vector at `p = (x, y)` (with `z = 1`). -/
def evalVec (p : Point) : Fin 10 → ℝ
  | 0 => p.1 ^ 3
  | 1 => p.1 ^ 2 * p.2
  | 2 => p.1 * p.2 ^ 2
  | 3 => p.2 ^ 3
  | 4 => p.1 ^ 2
  | 5 => p.1 * p.2
  | 6 => p.2 ^ 2
  | 7 => p.1
  | 8 => p.2
  | 9 => 1

@[simp] theorem formCoeffs_ofCoeffs (c : Fin 10 → ℝ) : formCoeffs (ofCoeffs c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem ofCoeffs_formCoeffs (F : Form ℝ) : ofCoeffs (formCoeffs F) = F := by
  cases F
  rfl

theorem evalVec_ne_zero (p : Point) : evalVec p ≠ 0 := by
  intro h
  have h9 := congrFun h 9
  norm_num [evalVec] at h9

theorem dotProduct_formCoeffs_evalVec (F : Form ℝ) (p : Point) :
    dotProduct (formCoeffs F) (evalVec p) = F.value p.1 p.2 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [dotProduct, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, formCoeffs, evalVec, Form.value]
  ring1

theorem dotProduct_evalVec_eq_value (c : Fin 10 → ℝ) (p : Point) :
    dotProduct c (evalVec p) = (ofCoeffs c).value p.1 p.2 := by
  have h := dotProduct_formCoeffs_evalVec (ofCoeffs c) p
  rwa [formCoeffs_ofCoeffs] at h

theorem ofCoeffs_sub_value (a b : Fin 10 → ℝ) (x y : ℝ) :
    (ofCoeffs (a - b)).value x y = (ofCoeffs a).value x y - (ofCoeffs b).value x y := by
  dsimp only [ofCoeffs, Form.value, Pi.sub_apply]
  ring1

theorem ofCoeffs_smul_value (r : ℝ) (a : Fin 10 → ℝ) (x y : ℝ) :
    (ofCoeffs (r • a)).value x y = r * (ofCoeffs a).value x y := by
  dsimp only [ofCoeffs, Form.value, Pi.smul_apply, smul_eq_mul]
  ring1

theorem formCoeffs_eq_zero_of_value_zero {F : Form ℝ} (h : ∀ x y : ℝ, F.value x y = 0) :
    formCoeffs F = 0 := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h20 := h 2 0
  have h30 := h 3 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h11 := h 1 1
  have h21 := h 2 1
  have h12 := h 1 2
  dsimp only [Form.value] at h00 h10 h20 h30 h01 h02 h03 h11 h21 h12
  have hc00 : F.c00 = 0 := by linarith
  have hc30 : F.c30 = 0 := by linarith
  have hc20 : F.c20 = 0 := by linarith
  have hc10 : F.c10 = 0 := by linarith
  have hc03 : F.c03 = 0 := by linarith
  have hc02 : F.c02 = 0 := by linarith
  have hc01 : F.c01 = 0 := by linarith
  have hc21 : F.c21 = 0 := by linarith
  have hc12 : F.c12 = 0 := by linarith
  have hc11 : F.c11 = 0 := by linarith
  funext i
  fin_cases i <;> simpa [formCoeffs]

theorem formCoeffs_eq_zero_iff (F : Form ℝ) :
    formCoeffs F = 0 ↔ ∀ x y : ℝ, F.value x y = 0 := by
  constructor
  · intro h x y
    have hdot := dotProduct_formCoeffs_evalVec F (x, y)
    rw [h, zero_dotProduct] at hdot
    exact hdot.symm
  · exact formCoeffs_eq_zero_of_value_zero

theorem exists_value_ne_zero_iff (F : Form ℝ) :
    (∃ x y : ℝ, F.value x y ≠ 0) ↔ formCoeffs F ≠ 0 := by
  rw [ne_eq, formCoeffs_eq_zero_iff]
  push Not
  rfl

theorem formCoeffs_ne_zero_of_full {F : Form ℝ} (hf : F.full) : formCoeffs F ≠ 0 := by
  intro h
  rcases hf with h30 | h21 | h12 | h03
  · exact h30 (congrFun h 0)
  · exact h21 (congrFun h 1)
  · exact h12 (congrFun h 2)
  · exact h03 (congrFun h 3)

theorem proportional_iff_exists_smul (F G : Form ℝ) :
    Proportional F G ↔ ∃ c : ℝ, c ≠ 0 ∧ formCoeffs F = c • formCoeffs G := by
  constructor
  · rintro ⟨c, hc, hval⟩
    refine ⟨c, hc, ?_⟩
    have hzero : formCoeffs (ofCoeffs (formCoeffs F - c • formCoeffs G)) = 0 := by
      rw [formCoeffs_eq_zero_iff]
      intro x y
      rw [ofCoeffs_sub_value, ofCoeffs_smul_value, ofCoeffs_formCoeffs, ofCoeffs_formCoeffs,
        hval, sub_self]
    rw [formCoeffs_ofCoeffs, sub_eq_zero] at hzero
    exact hzero
  · rintro ⟨c, hc, hvec⟩
    refine ⟨c, hc, fun x y => ?_⟩
    have hF := dotProduct_formCoeffs_evalVec F (x, y)
    have hG := dotProduct_formCoeffs_evalVec G (x, y)
    rw [← hF, ← hG, hvec, smul_dotProduct, smul_eq_mul]

theorem not_mem_span_iff_nonzero_and_different {F G : Form ℝ} :
    formCoeffs G ∉ Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) ↔
      formCoeffs G ≠ 0 ∧ OrchardPlane.differentForms F G := by
  rw [Submodule.mem_span_singleton, not_exists]
  constructor
  · intro h
    refine ⟨fun h0 => h 0 (by simp [h0]), ?_⟩
    by_contra hdiff
    obtain ⟨c, hc, heq⟩ := (proportional_iff_exists_smul F G).mp (proportional_iff.mpr hdiff)
    exact h c⁻¹ (by rw [heq, inv_smul_smul₀ hc])
  · rintro ⟨hG0, hdiff⟩ c hc
    by_cases hc0 : c = 0
    · subst hc0
      simp at hc
      exact hG0 hc.symm
    · have hprop : Proportional F G :=
        (proportional_iff_exists_smul F G).mpr ⟨c⁻¹, inv_ne_zero hc0, by rw [← hc, inv_smul_smul₀ hc0]⟩
      exact proportional_iff.mp hprop hdiff

/-- Linear evaluation map sending a cubic coefficient vector `c : Fin 10 → ℝ` to its
values `(c · evalVec (u 0), ..., c · evalVec (u (j - 1)))` at `u : Fin j → Point`. -/
def evalMap {j : ℕ} (u : Fin j → Point) : (Fin 10 → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
  Matrix.mulVecLin (fun i k => evalVec (u i) k)

theorem evalMap_apply {j : ℕ} (u : Fin j → Point) (c : Fin 10 → ℝ) (i : Fin j) :
    evalMap u c i = dotProduct c (evalVec (u i)) := by
  change (Matrix.mulVec (fun i k => evalVec (u i) k) c) i = dotProduct c (evalVec (u i))
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem mem_ker_evalMap_iff {j : ℕ} (u : Fin j → Point) (c : Fin 10 → ℝ) :
    c ∈ LinearMap.ker (evalMap u) ↔ ∀ i : Fin j, (ofCoeffs c).value (u i).1 (u i).2 = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [evalMap_apply, dotProduct_evalVec_eq_value, Pi.zero_apply]

theorem dotProduct_eq_zero_of_mem_span {j : ℕ} {u : Fin j → Point} {c : Fin 10 → ℝ}
    (hc : c ∈ LinearMap.ker (evalMap u)) {v : Fin 10 → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun i => evalVec (u i))) :
    dotProduct c v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi := congrFun (LinearMap.mem_ker.mp hc) i
    rwa [evalMap_apply, Pi.zero_apply] at hi
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- For any `j < 9` points and any cubic `F`, there exists a cubic coefficient vector `c`
vanishing at all `j` points that is NOT a scalar multiple of `formCoeffs F` (hence nonzero
and not proportional to `F`). -/
theorem exists_ker_not_mem_span {j : ℕ} (hj : j < 9) (u : Fin j → Point) (F : Form ℝ) :
    ∃ c ∈ LinearMap.ker (evalMap u),
      c ∉ Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalMap u)
  have h10 : Module.finrank ℝ (Fin 10 → ℝ) = 10 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range (evalMap u)) ≤ j := by
    calc
      Module.finrank ℝ (LinearMap.range (evalMap u))
          ≤ Module.finrank ℝ (Fin j → ℝ) := Submodule.finrank_le _
      _ = j := by simp
  have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker (evalMap u)) := by omega
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ))) ≤ 1 :=
    (finrank_span_le_card ({formCoeffs F} : Set (Fin 10 → ℝ))).trans (by simp)
  by_contra h
  push Not at h
  have hle : LinearMap.ker (evalMap u) ≤ Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) :=
    fun c hc => h c hc
  have hfin := Submodule.finrank_mono hle
  omega

/-- Nine points with linearly independent evaluation vectors make `evalMap u` surjective. -/
theorem evalMap_surjective {u : Fin 9 → Point}
    (hli : LinearIndependent ℝ (fun i => evalVec (u i))) :
    Function.Surjective (evalMap u) := by
  let W : Submodule ℝ (Fin 10 → ℝ) := Submodule.span ℝ (Set.range fun i => evalVec (u i))
  let b : Module.Basis (Fin 9) ℝ W := Module.Basis.span hli
  obtain ⟨proj, hproj⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  intro y
  let f : (Fin 10 → ℝ) →ₗ[ℝ] ℝ := (b.constr ℝ y).comp proj
  let c : Fin 10 → ℝ := fun k => f (Pi.single k 1)
  refine ⟨c, funext fun i => ?_⟩
  have hrep (v : Fin 10 → ℝ) : v = ∑ k : Fin 10, v k • Pi.single k (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hfdot (v : Fin 10 → ℝ) : dotProduct c v = f v := by
    conv_rhs => rw [hrep v]
    rw [map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, c]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [evalMap_apply, hfdot]
  have hbi : (b i : Fin 10 → ℝ) = evalVec (u i) :=
    Module.Basis.coe_span_apply hli i
  have hproj_eq : proj (evalVec (u i)) = b i := by
    have h1 := LinearMap.congr_fun hproj (b i)
    simpa [hbi] using h1
  change (b.constr ℝ y) (proj (evalVec (u i))) = y i
  rw [hproj_eq, Module.Basis.constr_basis]

/-- Nine points with linearly independent evaluation vectors cut out a 1-dimensional
kernel in the 10-dimensional cubic coefficient space. -/
theorem finrank_ker_evalMap_eq_one {u : Fin 9 → Point}
    (hli : LinearIndependent ℝ (fun i => evalVec (u i))) :
    Module.finrank ℝ (LinearMap.ker (evalMap u)) = 1 := by
  have hsurj : Function.Surjective (evalMap u) := evalMap_surjective hli
  have hrange : LinearMap.range (evalMap u) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank ℝ (LinearMap.range (evalMap u)) = 9 := by
    rw [hrange, finrank_top]
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalMap u)
  have h10 : Module.finrank ℝ (Fin 10 → ℝ) = 10 := by simp
  omega

/-- Two full cubics vanishing on 9 points with linearly independent evaluation vectors
must be proportional. -/
theorem proportional_of_nine_linearIndependent {u : Fin 9 → Point}
    (hli : LinearIndependent ℝ (fun i => evalVec (u i)))
    {F G : Form ℝ} (hf : F.full) (hg : G.full)
    (hF : ∀ i : Fin 9, F.value (u i).1 (u i).2 = 0)
    (hG : ∀ i : Fin 9, G.value (u i).1 (u i).2 = 0) :
    Proportional F G := by
  have hFker : formCoeffs F ∈ LinearMap.ker (evalMap u) := by
    rw [mem_ker_evalMap_iff]
    simpa [ofCoeffs_formCoeffs] using hF
  have hGker : formCoeffs G ∈ LinearMap.ker (evalMap u) := by
    rw [mem_ker_evalMap_iff]
    simpa [ofCoeffs_formCoeffs] using hG
  have hspan_le : Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) ≤ LinearMap.ker (evalMap u) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hFker)
  have hspan_rank : Module.finrank ℝ (Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ))) = 1 :=
    finrank_span_singleton (formCoeffs_ne_zero_of_full hf)
  have heq : Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) = LinearMap.ker (evalMap u) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_rank.trans (finrank_ker_evalMap_eq_one hli).symm)
  have hGmem : formCoeffs G ∈ Submodule.span ℝ ({formCoeffs F} : Set (Fin 10 → ℝ)) := by
    rw [heq]; exact hGker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hGmem
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    simp at hc
    exact formCoeffs_ne_zero_of_full hg hc.symm
  exact (proportional_iff_exists_smul F G).mpr ⟨c⁻¹, inv_ne_zero hc0, by rw [← hc, inv_smul_smul₀ hc0]⟩

/-- Two full cubics vanishing on 9 points with linearly independent evaluation vectors
have identical zero sets in `S`. -/
theorem zeroSet_eq_of_nine_linearIndependent {S : Finset Point} {u : Fin 9 → Point}
    (hli : LinearIndependent ℝ (fun i => evalVec (u i)))
    {F G : Form ℝ} (hf : F.full) (hg : G.full)
    (hF : ∀ i : Fin 9, F.value (u i).1 (u i).2 = 0)
    (hG : ∀ i : Fin 9, G.value (u i).1 (u i).2 = 0) :
    zeroSet S F = zeroSet S G := by
  have hprop := proportional_of_nine_linearIndependent hli hf hg hF hG
  ext p
  rw [mem_zeroSet, mem_zeroSet, hprop.zero_iff p]

#print axioms evalVec_ne_zero
#print axioms dotProduct_formCoeffs_evalVec
#print axioms formCoeffs_eq_zero_iff
#print axioms proportional_iff_exists_smul
#print axioms not_mem_span_iff_nonzero_and_different
#print axioms exists_ker_not_mem_span
#print axioms finrank_ker_evalMap_eq_one
#print axioms proportional_of_nine_linearIndependent
#print axioms zeroSet_eq_of_nine_linearIndependent

end Orchard.RealRows.TheoremC
