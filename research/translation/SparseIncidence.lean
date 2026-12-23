import research.translation.GridBarrier
import research.translation.ShiftIdeal
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}
open Filter Topology
variable {P : ℕ → Finset Point} {B : ℕ → Finset Homogeneous} {X : ℕ → Finset Point}

/-- Normalized power criterion. The pairs (1,2), (2,3) and (1,1) give
the three proposed exponents without fractional powers at the interface. -/
def PowerBound (a b : ℕ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ H : Finset Homogeneous, N ≤ H.card → Parent H →
    ∀ E : Finset Point, (∀ p ∈ E, lift p ∉ H) → (E.card:ℝ) ≤ Real.sqrt H.card →
      ((incidence H E:ℝ)/H.card)^b ≤ C * ((E.card:ℝ)/Real.sqrt H.card)^a

theorem PowerBound.sparse {a b : ℕ} (h : PowerBound a b) (ha : 0 < a) (hb : 0 < b) :
    SparseSum := by
  obtain ⟨C,N,k⟩ := h
  intro B X sp
  have l := (sp.2.2.pow a).const_mul C
  rw [zero_pow ha.ne',mul_zero] at l
  apply squeeze_power hb l
  filter_upwards [sp.1.eventually (eventually_ge_atTop (max N 1)),sp.2.1,
    sp.2.2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i big p sm
  have z : 0 < ((B i).card:ℝ) := by exact_mod_cast (show 0 < (B i).card by omega)
  exact ⟨by positivity,k _ ((le_max_left _ _).trans big) p.1 _ p.2
    ((div_le_one (Real.sqrt_pos.mpr z)).mp (le_of_lt sm))⟩

theorem quantization_criteria : (Scalar ↔ Weighted) ∧ (Weighted ↔ SparseSum) ∧
    (SparseSum ↔ UniformTail) :=
  ⟨scalar_iff_weighted,weighted_iff_sparse,sparse_iff_tail⟩

#print axioms quantization_criteria

end Spectrum
end Orchard.RealRows.TheoremC
