import research.translation.SweepRichSupports
import research.translation.Phase7Traces

/-!
# 9-DOF Rich-Pair Mass Bound via Dyadic Shell Summation (Phase 7.2A)

Connects `SweepRichSupports.rich_supports_bound` to
`Phase7Traces.richPairAt_mass_of_slice_bound`, eliminating all `log n` factors
to obtain the exact `n^9 / lo^15 + n * hi` bound for `Grid.mass S S (RichPairAt S lo hi)`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- General 9-DOF rich-pair mass bound over `[lo, hi]` with abstract local constant `C_loc`. -/
theorem pair_mass_bound {S : Finset Point} {lo hi C_loc : ℕ}
    (hlo : 1 ≤ lo)
    (hloc : ∀ V ⊆ tracesAt S lo hi, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    lo ^ 15 * Grid.mass S S (RichPairAt S lo hi) ≤
      8 * (sweepC1Base * max C_loc 1) * S.card ^ 9 +
      16 * (sweepC2Base * max C_loc 1) * S.card * hi * lo ^ 15 := by
  refine richPairAt_mass_of_slice_bound hlo fun r hrlo _ => ?_
  let Fr := (tracesAt S lo hi).filter fun X => r ≤ X.card ∧ X.card < 2 * r
  have hsub : Fr ⊆ tracesAt S lo hi := filter_subset _ _
  have hloc' : ∀ V ⊆ Fr, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9 :=
    fun V hV B => hloc V (hV.trans hsub) B
  have hf : ∀ X ∈ Fr, Support S X ∧ r ≤ X.card := by
    intro X hX
    obtain ⟨hXt, hrX, _⟩ := mem_filter.mp hX
    exact ⟨(mem_filter.mp hXt).2.1, hrX⟩
  exact rich_supports_bound hloc' hf (hlo.trans hrlo)

/-- Specialization of `pair_mass_bound` at `C_loc = 2` (matching `block_bound_nine_two`). -/
theorem pair_mass_bound_two {S : Finset Point} {lo hi : ℕ}
    (hlo : 1 ≤ lo)
    (hloc : ∀ V ⊆ tracesAt S lo hi, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + 2 * B.card ^ 9) :
    lo ^ 15 * Grid.mass S S (RichPairAt S lo hi) ≤
      16 * sweepC1Base * S.card ^ 9 +
      32 * sweepC2Base * S.card * hi * lo ^ 15 := by
  have h := pair_mass_bound hlo hloc
  have hmax : max (2 : ℕ) 1 = 2 := by decide
  rw [hmax] at h
  calc
    lo ^ 15 * Grid.mass S S (RichPairAt S lo hi)
        ≤ 8 * (sweepC1Base * 2) * S.card ^ 9 +
            16 * (sweepC2Base * 2) * S.card * hi * lo ^ 15 := h
    _ = 16 * sweepC1Base * S.card ^ 9 +
          32 * sweepC2Base * S.card * hi * lo ^ 15 := by ring

#print axioms pair_mass_bound
#print axioms pair_mass_bound_two

end Orchard.RealRows.TheoremC
