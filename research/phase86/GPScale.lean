import research.phase86.GPBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Phase 8.6. A layer of shortest sizes in [t^3,8t^3) uses B=⌊t^5⌋+1.
    Multiplication by t makes the one-layer bound independent of the scale. -/
namespace OrchardAudit86.GP

open Finset
noncomputable section

def width (t : ℝ) : ℕ := ⌊t^5⌋₊ + 1

theorem width_bounds {t : ℝ} (ht : 1 ≤ t) :
    t^5 ≤ (width t : ℝ) ∧ (width t : ℝ) ≤ 2*t^5 := by
  have ht' : 1 ≤ t^5 := one_le_pow₀ ht
  unfold width
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨(Nat.lt_floor_add_one _).le,by linarith [Nat.floor_le (by linarith : 0 ≤ t^5)]⟩

def depthFactor (D : ℕ) : ℝ := Real.sqrt (512*((D : ℝ) + 1)^3)

theorem width_factor {t : ℝ} (ht : 1 ≤ t) (D : ℕ) :
    Real.sqrt (8*t^3 * (2*((D : ℝ)+1)*(width t))^3) ≤ depthFactor D * t^9 := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  unfold depthFactor
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow _ _ 2,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 8*t^3 * (2*((D : ℝ)+1)*(2*t^5))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (width_bounds ht).2 (by positivity)
    _ = _ := by ring

theorem block_count {t n K : ℝ} (N : ℕ) (ht : 1 ≤ t) (hn : t^6 ≤ n)
    (hN : (N : ℝ)*t^5 ≤ K*n^2) :
    ((N / width t + 1 : ℕ) : ℝ) * t^10 ≤ (K+1)*n^2 := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have h : ((N / width t : ℕ) : ℝ)*t^5 ≤ N := by
    apply le_trans (mul_le_mul_of_nonneg_left (width_bounds ht).1 (by positivity))
    exact_mod_cast Nat.div_mul_le_self N (width t)
  have h' : t^10 ≤ n^2 := by
    apply le_trans (pow_le_pow_right₀ ht (by decide : 10 ≤ 12))
    rw [show 12 = 6 * 2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn 2
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ = (((N / width t : ℕ) : ℝ)*t^5)*t^5 + t^10 := by ring
    _ ≤ K*n^2 + n^2 := add_le_add ((mul_le_mul_of_nonneg_right h (by positivity)).trans hN) h'
    _ = _ := by ring

variable {C P T : Type*} [DecidableEq P]

/-- The geometric schedule hypotheses are kept separate from the algebraic
pole data. N counts pieces, not events, and tickets need not be distinct. -/
structure SmallLayer (S : Finset C) (q : Timeline T) (e : Timeline.Events C)
    (g : PoleTable C P T) (D : ℕ) (n K t : ℝ) : Prop where
  range : t^6 ≤ n
  pieces : (q.N : ℝ)*t^5 ≤ K*n^2
  schedule : q.Sorted (width t) D
  assigned : q.Realizes e g S
  poles : g.Valid S (8*t^3)

theorem small_layer_bound {S : Finset C} {q : Timeline T} {e : Timeline.Events C}
    {g : PoleTable C P T} {D : ℕ} {n K t : ℝ} (ht : 1 ≤ t)
    (h : SmallLayer S q e g D n K t) :
    (S.card : ℝ)*t ≤ depthFactor D * ((K+1)*n^2) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hp : 0 < width t := Nat.succ_pos _
  have h₁ := Timeline.schedule_bound h.schedule hp h.assigned h.poles (by positivity)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (width_factor ht D) (by positivity))
  calc
    _ ≤ (((q.N / width t + 1 : ℕ) : ℝ) * (depthFactor D * t^9))*t :=
      mul_le_mul_of_nonneg_right h₂ ht₀
    _ = depthFactor D * (((q.N / width t + 1 : ℕ) : ℝ) * t^10) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (block_count q.N ht h.range h.pieces)
      (Real.sqrt_nonneg _)

#print axioms width_bounds
#print axioms width_factor
#print axioms block_count
#print axioms small_layer_bound

end
end OrchardAudit86.GP
