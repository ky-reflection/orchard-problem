import research.translation.CStatementAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Downstream semantic check. The stability proof itself does not import
real powers. Here the input is written with a real exponent, the budget
with a real ceiling, and the conclusion includes an actual subgroup. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)

theorem real_exponent (d n : ℕ) :
    (d : ℝ) ≤ (n : ℝ) ^ (1.5001 : ℝ) ↔ d^10000 ≤ n^15001 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have e : (1.5001 : ℝ) * ((10000 : ℕ) : ℝ) = ((15001 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_le_rpow_iff (Nat.cast_nonneg d) (Real.rpow_nonneg hn _)
    (show 0 < ((10000 : ℕ) : ℝ) by norm_num),← Real.rpow_mul hn,e,
    Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem real_ceiling {S : Finset Point} (hn : 0 < S.card) :
    max 1 ⌈(defects S : ℝ) / S.card⌉₊ = budget S := by
  have p : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have e (b : ℕ) (hb : 1 ≤ b) :
      max 1 ⌈(defects S : ℝ) / S.card⌉₊ ≤ b ↔ budget S ≤ b := by
    rw [max_le_iff,and_iff_right hb,Nat.ceil_le,div_le_iff₀ p,ceiling hn hb]
    norm_cast
  exact le_antisymm ((e _ (le_max_left _ _)).mpr le_rfl)
    ((e _ (le_max_left _ _)).mp le_rfl)

def Translate {C : Curve} (B : Finset (Pt C)) : Prop :=
  ∃ o : Pt C, letI := asGroup o (medial C)
    ∃ (H : AddSubgroup (Pt C)) (_ : Fintype H) (a : Pt C),
      B = univ.image (fun h : H => (h : Pt C) + a)

theorem translate {C : Curve} {B : Finset (Pt C)} (h : B.Nonempty)
    (closed : ∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) : Translate B := by
  obtain ⟨a,ha⟩ := h
  let _ := asGroup a (medial C)
  have c : CompletionClosed (star a a) B := by
    intro p hp q hq
    rw [completion a (medial C)]
    exact closed p hp q hq
  obtain ⟨H,f,_,_,e⟩ := c.recenter ha
  exact ⟨a,H,f,a,e⟩

def RealStatement : Prop :=
  ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
    ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧ Translate B ∧
      (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧
      (S.image lift \ B.image Pt.rep).card + (B.image Pt.rep \ S.image lift).card ≤
        1254 * max 1 ⌈(D : ℝ) / S.card⌉₊

theorem statement_iff_real : Statement ↔ RealStatement := by
  rw [statement_iff_direct]
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N+1,?_⟩
    intro S hn
    have k := h S (by omega)
    dsimp only at k ⊢
    rw [defect_exact,Nat.add_sub_cancel_left] at k ⊢
    rw [real_exponent,real_ceiling (by omega)]
    intro d
    have hp : 1 ≤ budget S := le_max_left _ _
    obtain ⟨C,B,u,c,b⟩ := k d _ hp ((ceiling (by omega) hp).mp le_rfl)
    exact ⟨C,B,u,translate u c,c,b⟩
  rintro ⟨N,h⟩
  refine ⟨N+1,?_⟩
  intro S hn
  have k := h S (by omega)
  dsimp only at k ⊢
  rw [defect_exact,Nat.add_sub_cancel_left] at k ⊢
  rw [real_exponent,real_ceiling (by omega)] at k
  intro d b hb hd
  obtain ⟨C,B,u,_,c,z⟩ := k d
  exact ⟨C,B,u,c,z.trans (Nat.mul_le_mul_left _ ((ceiling (by omega) hb).mpr hd))⟩

theorem real_C : RealStatement := statement_iff_real.mp theorem_C

#print axioms real_C
end Orchard.RealRows.TheoremC
