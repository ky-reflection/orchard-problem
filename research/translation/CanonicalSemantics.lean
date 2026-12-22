import research.translation.CanonicalStability
import research.translation.CSemantics

/-! An independently phrased consumer statement with the actual point
sets, the real exponent, the real ceiling and the finite subgroup.
The only uniquely quantified variable is the normalized projective set.
The competing sets in the reverse estimate have no radius restriction. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)

variable {S A : Finset Point} {H H' : Finset Homogeneous} {b : ℕ}

def RealParent (H : Finset Homogeneous) : Prop :=
  ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧ Translate B ∧
    (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧ H = B.image Pt.rep

theorem parent_iff_real (H : Finset Homogeneous) : Parent H ↔ RealParent H := by
  rw [parent_iff]
  constructor
  · rintro ⟨C,B,h,c,e⟩
    exact ⟨C,B,h,translate h c,c,e⟩
  rintro ⟨C,B,h,_,c,e⟩
  exact ⟨C,B,h,c,e⟩

/-- The recovered set is nonempty and each of its points is normalized,
including any points on the line at infinity. -/
theorem real_parent_normal (h : RealParent H) :
    H.Nonempty ∧ ∀ x ∈ H, Normal x := by
  obtain ⟨C,B,n,_,_,rfl⟩ := h
  refine ⟨n.image _,?_⟩
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact p.normal

theorem exact_lines (S : Finset (ℝ × ℝ)) (l : Set (ℝ × ℝ)) :
    l ∈ linesOfSize S 3 ↔ IsLine l ∧ (S.filter (· ∈ l)).card = 3 :=
  mem_linesOfSize (by decide)

/-- No subtraction of natural numbers loses a negative term.
The raw ordered-pair count is twice the deficit, also at sizes 0 and 1. -/
theorem raw_defect (S : Finset (ℝ × ℝ)) :
    let t := (linesOfSize S 3).card
    3*t ≤ S.card.choose 2 ∧ S.card.choose 2 - 3*t = defects S ∧
      (S.offDiag.filter fun xy =>
        (S.filter fun z => Collinear xy.1 xy.2 z).card ≠ 3).card =
        2*(S.card.choose 2 - 3*t) := by
  dsimp only
  rw [defect_exact,Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _,rfl,?_⟩
  rw [← card_defectPairs]
  congr 1
  ext xy
  rw [mem_filter,mem_offDiag,mem_defectPairs]
  change (_ ∧ (pointsOn S (line xy.1 xy.2)).card ≠ 3) ↔ _
  tauto

theorem real_edit_bound (S : Finset (ℝ × ℝ)) (h : RealParent H) :
    S.card.choose 2 - 3 * (linesOfSize S 3).card ≤ S.card + 2*S.card*
      ((S.image lift \ H).card + (H \ S.image lift).card) := by
  rw [(raw_defect S).2.1,← edits_eq]
  exact edit_bound S ((parent_iff_real _).mpr h)

def RealStatementPlus : Prop :=
  ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    let dist := fun H : Finset Homogeneous =>
      (S.image lift \ H).card + (H \ S.image lift).card
    (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
    (∃! H : Finset Homogeneous, RealParent H ∧
      dist H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
    ∀ K : Finset Homogeneous, RealParent K → D ≤ S.card + 2*S.card*dist K

theorem statement_plus_iff_real : StatementPlus ↔ RealStatementPlus := by
  constructor
  · rintro ⟨N,k⟩
    refine ⟨N+1,?_⟩
    intro S hn
    have h := k S (by omega)
    simp only [(raw_defect S).2.1,real_exponent,real_ceiling (by omega : 0 < S.card),
      InRange,NearParent,parent_iff_real,edits_eq] at h ⊢
    exact h
  rintro ⟨N,k⟩
  refine ⟨N+1,?_⟩
  intro S hn
  have h := k S (by omega)
  simp only [(raw_defect S).2.1,real_exponent,real_ceiling (by omega : 0 < S.card),
    InRange,NearParent,parent_iff_real,edits_eq] at h ⊢
  exact h

theorem real_C_plus : RealStatementPlus := statement_plus_iff_real.mp theorem_C_plus

theorem NearParent.ratio (h : NearParent S H) (hn : 0 < S.card) :
    (1 + (defects S : ℝ) / S.card) / 2 ≤ 1 + (edits S H : ℝ) ∧
    1 + (edits S H : ℝ) ≤ 1255 * (1 + (defects S : ℝ) / S.card) := by
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have low : (defects S : ℝ) / S.card ≤ 1 + 2*(edits S H : ℝ) := by
    rw [div_le_iff₀ pos]
    have e : (defects S : ℝ) ≤ S.card + 2*(S.card : ℝ)*edits S H := by
      exact_mod_cast edit_bound S h.1
    linarith only [e]
  have hi : (edits S H : ℝ) ≤ 1254 * (budget S : ℝ) := by exact_mod_cast h.2
  have z := div_nonneg (Nat.cast_nonneg (α := ℝ) (defects S)) pos.le
  have bound : (budget S : ℝ) ≤ 1 + (defects S : ℝ) / S.card := by
    rw [← real_ceiling hn,Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_right z) (by rw [add_comm]; exact (Nat.ceil_lt_add_one z).le)
  constructor <;> linarith only [low,hi,z,bound]

/-- The infimum is attained by a unique normalized parent. The bound on
edits retains 1254. The extra unit in the ratio covers small defect. -/
theorem canonical_distance :
    ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
      (∃! H, RealParent H ∧ edits S H = editDistance S) ∧
      editDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
      (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
      1 + (editDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) := by
  obtain ⟨N,k⟩ := theorem_C_plus
  refine ⟨max N (60000^3),?_⟩
  intro S hn
  have hn' : 60000^3 ≤ S.card := (le_max_right _ _).trans hn
  have pos : 0 < S.card := by omega
  dsimp only
  rw [(raw_defect S).2.1,real_exponent,real_ceiling pos]
  intro hr
  obtain ⟨H,h,_⟩ := (k S ((le_max_left _ _).trans hn) hr).1
  refine ⟨?_,?_,?_⟩
  · simpa only [parent_iff_real] using h.is_unique_nearest hn' hr
  · rw [h.distance hn' hr]
    exact h.2
  rw [h.distance hn' hr]
  exact h.ratio pos

#print axioms canonical_distance
#print axioms raw_defect
#print axioms real_edit_bound
#print axioms statement_plus_iff_real
#print axioms real_C_plus

end Orchard.RealRows.TheoremC
