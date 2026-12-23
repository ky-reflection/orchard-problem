import research.translation.EvalLocalIncidence
import research.translation.SweepPairMass
import research.translation.Phase7Scale
import research.translation.Phase7Conics
import research.translation.Phase7PencilBridge

/-!
# Unconditional `23/15` Orchard Endpoint Theorem (`Theorem D₀`)

Assembles the full Phase 7.2A pipeline with zero sorry and zero external hypotheses:
- 9-DOF local block incidence (`EvalLocalIncidence.block_bound_nine_two_subset`),
- Dyadic 9-DOF rich-pair mass bound (`SweepPairMass.pair_mass_bound_two`),
- Parametric non-circular `23/15` scale & tail closure (`Phase7Scale`),
- Unconditional conic exclusion (`Phase7Conics.phase7_small_conics_unconditional`),
- Phase 7.1B filtered pencil obstruction (`Phase7PencilBridge.phase7_goodClean_obstruction`),
- Canonical model & cubic recovery (`Phase7Recovery` / `TheoremCTail`).

Establishes:
- `theorem_D0_rich_pair`
- `theorem_D0_explicit`
- `theorem_D0`
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Sweep tail constant `C₁` at `C_loc = 2`. -/
abbrev C₁_D0 : ℕ := 2 * sweepC1Base

/-- Sweep tail constant `C₂` at `C_loc = 2`. -/
abbrev C₂_D0 : ℕ := 2 * sweepC2Base

/-- Explicit endpoint defect constant `C` for `C * defects S ^ 15 ≤ S.card ^ 23`. -/
abbrev C_D0 : ℕ := Grid.scaleC C₁_D0 C₂_D0

/-- Explicit endpoint sample-size threshold `N` for `Theorem D₀`. -/
abbrev N_D0 : ℕ := Grid.scaleN C₂_D0

theorem C_D0_pos : 0 < C_D0 := Grid.scaleC_pos C₁_D0 C₂_D0

theorem N_D0_ge : 300 ^ 15 ≤ N_D0 := Grid.three_hundred_pow_le_scaleN C₂_D0

/-- Unconditional rich-pair mass bound at the `Theorem D₀` window scale
`t = scaleA C₁_D0 * s ^ 7`. -/
theorem theorem_D0_rich_pair {S : Finset Point} {s t : ℕ}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23)
    (hs : 300 ≤ s) (hlo : s ^ 15 ≤ S.card) (hhi : S.card ≤ (s + 1) ^ 15)
    (ht : t = Grid.scaleA C₁_D0 * s ^ 7) :
    6000000 * Grid.mass S S (RichPairAt S (t + 3) (203 * budget S)) ≤ S.card ^ 2 := by
  have hloc : ∀ V ⊆ tracesAt S (t + 3) (203 * budget S), ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + 2 * B.card ^ 9 :=
    block_bound_nine_two_subset fun X hX => (mem_filter.mp hX).2.1
  have hpm := pair_mass_bound_two (by omega : 1 ≤ t + 3) hloc
  have htail : (t + 3) ^ 15 * Grid.mass S S (RichPairAt S (t + 3) (203 * budget S)) ≤
      8 * C₁_D0 * S.card ^ 9 +
      16 * C₂_D0 * S.card * (203 * budget S) * (t + 3) ^ 15 := by
    calc
      (t + 3) ^ 15 * Grid.mass S S (RichPairAt S (t + 3) (203 * budget S))
          ≤ 16 * sweepC1Base * S.card ^ 9 +
              32 * sweepC2Base * S.card * (203 * budget S) * (t + 3) ^ 15 := hpm
      _ = 8 * C₁_D0 * S.card ^ 9 +
            16 * C₂_D0 * S.card * (203 * budget S) * (t + 3) ^ 15 := by
              dsimp [C₁_D0, C₂_D0]; ring
  exact rich_mass_le_of_tail hn hD hs hlo hhi ht htail

/-- Explicit unconditional `23/15` Orchard endpoint theorem:
every finite planar point set `S` with `N_D0 ≤ S.card` and
`C_D0 * defects S ^ 15 ≤ S.card ^ 23` satisfies `Conclusion S`. -/
theorem theorem_D0_explicit {S : Finset Point}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23) :
    Conclusion S := by
  let rich : ℕ := S.card ^ 2 / 6000000
  have hrich : 6000000 * rich ≤ S.card ^ 2 := Nat.mul_div_le (S.card ^ 2) 6000000
  obtain ⟨s, t, L, Δ, J, hs, hlo, hhi, ht_eq, _, _, _,
      ht3, _, _, hJ4, hJD, hJL, hov, _, _, hbilN, hbilD, hbudget⟩ :=
    Grid.phase7_endpoint_for_scale
      (Grid.three_le_scaleA C₁_D0)
      (Grid.mul_scaleA_le_scaleM C₁_D0 C₂_D0)
      (N_D0_ge.trans hn) hD hrich
  have hq : SmallConics S := phase7_small_conics_unconditional hbilN hbilD
  have hn30k : 30000 ≤ S.card := by omega
  have h60k : 60000 * defects S ≤ S.card ^ 2 :=
    (Nat.mul_le_mul_right _ (by decide : 60000 ≤ 1000000000)).trans hbilD
  have hbud : 30000 * budget S ≤ S.card := size_of_small_ratio hn30k h60k
  have hb : 1 ≤ budget S := le_max_left _ _
  have hd : defects S ≤ budget S * S.card := (ceiling (by omega : 0 < S.card) hb).mp le_rfl
  obtain ⟨c, hc⟩ := input hb hd hbud
  by_cases hL : Large S
  · exact recover hc hbud hL
  · have hshort : ShortSupportsAt S (203 * budget S) := (small hc (by omega) hL hq).at
    have hmass : 6000000 * Grid.mass S S (RichPairAt S (t + 3) (203 * budget S)) ≤ S.card ^ 2 :=
      theorem_D0_rich_pair hn hD hs hlo hhi ht_eq
    have hmass_le : Grid.mass S S (RichPairAt S (t + 3) (203 * budget S)) ≤ rich := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 6000000)).mpr ?_
      rwa [Nat.mul_comm]
    obtain ⟨u, N_nc, N_rare, hu, hnc, hrare, hgap⟩ :=
      phase7_goodClean_obstruction ht3 (by omega : 200 ≤ S.card) hJ4 hJD hJL hov hc hshort
    have hu' : (Δ + 1) * u ≤ 540 * t * (Δ + 1) * defects S + 108 * S.card * defects S +
        6 * (Δ + 1) * rich :=
      hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (6 * (Δ + 1)) hmass_le) _)
    have hle := hbudget u N_nc N_rare hu' hnc hrare
    omega

/-- Existential form of the unconditional `23/15` Orchard endpoint theorem (`Theorem D₀`). -/
theorem theorem_D0 :
    ∃ C N : ℕ, 0 < C ∧ ∀ S : Finset Point,
      N ≤ S.card → C * defects S ^ 15 ≤ S.card ^ 23 → Conclusion S :=
  ⟨C_D0, N_D0, C_D0_pos, fun _ hn hD => theorem_D0_explicit hn hD⟩

#print axioms C_D0_pos
#print axioms N_D0_ge
#print axioms theorem_D0_rich_pair
#print axioms theorem_D0_explicit
#print axioms theorem_D0

end Orchard.RealRows.TheoremC
