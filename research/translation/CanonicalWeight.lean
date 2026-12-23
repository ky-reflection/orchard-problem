import research.translation.LossCriterion
import Mathlib.Analysis.Real.Sqrt
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

open Filter Topology

/-- The default ∅ is used only where existence or uniqueness may fail. -/
def model (S : Finset Point) :=
  if h : ∃! H, decodes S H then Classical.choose h else ∅

theorem model_eq (hn : 27 ≤ S.card) (h : decodes S H) : model S = H := by
  have u : ∃! K, decodes S K := ⟨H,h,fun K e => third_radius hn e.1 h.1 e.2 h.2⟩
  rw [model,dite_eq_left u]
  exact ((Classical.choose_spec u).2 H h).symm

def scale (S : Finset Point) := Real.sqrt (S.card : ℝ)
def normalized (S : Finset Point) : ℝ := (defects S:ℝ)/(S.card*scale S)
def relative (S : Finset Point) : ℝ := (weight S+1:ℝ)/scale S
def lossRatio (S : Finset Point) : ℝ := (destruction S (model S):ℝ)/S.card

theorem scale_pos (hn : 0 < S.card) : 0 < scale S :=
  Real.sqrt_pos.mpr (by exact_mod_cast hn)

theorem normalized_range (hn : 0 < S.card) (h : normalized S ≤ 1) : InRange S := by
  have z : 0 < (S.card:ℝ) := by exact_mod_cast hn
  have d : (defects S:ℝ) ≤ (S.card:ℝ)*scale S :=
    (div_le_one (mul_pos z (scale_pos hn))).mp h
  have k := pow_le_pow_left₀ (Nat.cast_nonneg _) d 2
  rw [mul_pow,scale,Real.sq_sqrt z.le,← pow_succ] at k
  have e : defects S ^ 2 ≤ S.card ^ 3 := by exact_mod_cast k
  apply (show defects S^10000 ≤ S.card^15000 from ?_).trans
    (Nat.pow_le_pow_right hn (by decide))
  have t := Nat.pow_le_pow_left e 5000
  rw [← pow_mul,← pow_mul] at t
  exact t

theorem relative_bound (hn : 0 < S.card) (e : weight S ≤ 2508*budget S) :
    relative S ≤ 2509*((scale S)⁻¹+normalized S) := by
  have v := scale_pos hn
  have z := div_nonneg (Nat.cast_nonneg (α := ℝ) (defects S)) (Nat.cast_nonneg S.card)
  have b : (budget S:ℝ) ≤ 1 + (defects S:ℝ)/S.card := by
    rw [← real_ceiling hn,Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_right z) (by rw [add_comm]; exact (Nat.ceil_lt_add_one z).le)
  have l : (weight S:ℝ) ≤ 2508*(budget S:ℝ) := by exact_mod_cast e
  rw [relative,normalized,div_mul_eq_div_div,← one_div,← add_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right v]
  linarith only [b,z,l]

theorem model_control : ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card → normalized S ≤ 1 →
    0 < S.card ∧ decodes S (model S) ∧ weight S = cost S (model S) ∧
    relative S ≤ 2509*((scale S)⁻¹+normalized S) := by
  obtain ⟨N,k⟩ := theorem_C_plus
  refine ⟨max N (60000^3),?_⟩
  intro S hn h
  have n : 60000^3 ≤ S.card := (le_max_right _ _).trans hn
  have pos : 0 < S.card := by omega
  have r := normalized_range pos h
  obtain ⟨H,d,_⟩ := (k S ((le_max_left _ _).trans hn) r).1
  obtain ⟨a,b,c⟩ := decode_near n r d
  rw [model_eq (by omega) a]
  exact ⟨pos,a,b,relative_bound pos c⟩

theorem remainder_bound (hn : 0 < S.card) (p : Parent (model S))
    (e : weight S = cost S (model S)) :
    |error S - 6*lossRatio S| ≤ 50 * (relative S)^2 := by
  have u := destruction_bound S p
  rw [← e] at u
  have l : 2*(defects S:ℝ) ≤ (weight S+2:ℝ)*S.card + 6*(destruction S (model S):ℝ) := by
    exact_mod_cast u.1
  have r : (weight S+2:ℝ)*S.card + 6*(destruction S (model S):ℝ) ≤
      2*(defects S:ℝ) + 50*(weight S+1:ℝ)^2 := by exact_mod_cast u.2
  have z : 0 < (S.card:ℝ) := by exact_mod_cast hn
  rw [error,lossRatio,relative,div_pow,scale,Real.sq_sqrt z.le,← mul_div_assoc,
    ← mul_div_assoc,div_sub' z.ne',← sub_div,abs_div,abs_of_pos z,div_le_div_iff_of_pos_right z,abs_le]
  constructor <;> nlinarith only [l,r,sq_nonneg (weight S+1:ℝ)]

end Spectrum

end Orchard.RealRows.TheoremC
