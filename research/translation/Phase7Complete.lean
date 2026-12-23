import research.translation.Phase7Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic & Fixed-Exponent Corollaries of `Theorem D₀` (Phase 7.2A Complete)

Derives the standard asymptotic and fixed-exponent formulations directly from
`Phase7Endpoint.theorem_D0_explicit`:
1. `theorem_D0_little_o_pow`: root-free ratio `defects(P_i)^15 / |P_i|^23 → 0`.
2. `theorem_D0_little_o`: standard `defects(P_i) = o(|P_i|^{23/15})`.
3. `theorem_D0_fixed_alpha`: arbitrary fixed `α < 23/15` and arbitrary constant `K : ℝ`.
4. `theorem_D0_exp_153`: concrete rational-exponent corollary `D^100 ≤ n^153` (`α = 1.53`).
-/

noncomputable section
open scoped Classical
open Finset Filter Topology

namespace Orchard.RealRows.TheoremC

/-- Root-free asymptotic `23/15` theorem: if `|P_i| → ∞` and
`defects(P_i)^15 / |P_i|^23 → 0`, then `Conclusion (P i)` holds eventually. -/
theorem theorem_D0_little_o_pow {P : ℕ → Finset Point}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => ((defects (P i) : ℝ) ^ 15) / ((P i).card : ℝ) ^ 23) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Conclusion (P i) := by
  have hC_pos : 0 < (C_D0 : ℝ) := by exact_mod_cast C_D0_pos
  filter_upwards [hn.eventually (eventually_ge_atTop N_D0),
    hd.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (C_D0 : ℝ)))] with i hni hdi
  refine theorem_D0_explicit hni ?_
  have hn_pos : 0 < ((P i).card : ℝ) := by
    have h1 : 0 < (P i).card :=
      Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15) (N_D0_ge.trans hni)
    exact_mod_cast h1
  have hmul := (div_lt_div_iff₀ (pow_pos hn_pos 23) hC_pos).mp hdi
  rw [one_mul, mul_comm] at hmul
  exact_mod_cast hmul.le

/-- Standard `o(n^{23/15})` asymptotic theorem: if `|P_i| → ∞` and
`defects(P_i) / |P_i|^{23/15} → 0`, then `Conclusion (P i)` holds eventually. -/
theorem theorem_D0_little_o {P : ℕ → Finset Point}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => (defects (P i) : ℝ) / ((P i).card : ℝ) ^ ((23 : ℝ) / 15))
      atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Conclusion (P i) := by
  have hpow : Tendsto (fun i => ((defects (P i) : ℝ) ^ 15) / ((P i).card : ℝ) ^ 23)
      atTop (𝓝 0) := by
    have h15 : Tendsto
        (fun i => ((defects (P i) : ℝ) / ((P i).card : ℝ) ^ ((23 : ℝ) / 15)) ^ 15)
        atTop (𝓝 ((0 : ℝ) ^ 15)) := hd.pow 15
    rw [zero_pow (by decide : 15 ≠ 0)] at h15
    refine h15.congr fun i => ?_
    rw [div_pow, ← Real.rpow_natCast (((P i).card : ℝ) ^ ((23 : ℝ) / 15)) 15,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : ((23 : ℝ) / 15) * (15 : ℕ) = (23 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  exact theorem_D0_little_o_pow hn hpow

/-- Fixed-exponent theorem for any `α < 23 / 15` and any constant `K : ℝ`:
every sufficiently large `S` with `defects S ≤ K * |S|^α` satisfies `Conclusion S`. -/
theorem theorem_D0_fixed_alpha {α : ℝ} (hα : α < (23 : ℝ) / 15) (K : ℝ) :
    ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card →
      (defects S : ℝ) ≤ K * (S.card : ℝ) ^ α → Conclusion S := by
  by_cases hK : K ≤ 0
  · refine ⟨N_D0, fun S hS hD => theorem_D0_explicit hS ?_⟩
    have h0 : (defects S : ℝ) ≤ 0 :=
      hD.trans (mul_nonpos_of_nonpos_of_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hdef : defects S = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp [hdef]
  · have hK : 0 < K := lt_of_not_ge hK
    have hδ : (0 : ℝ) < 23 - 15 * α := by linarith
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (23 - 15 * α)) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp (hlim.eventually (eventually_ge_atTop ((C_D0 : ℝ) * K ^ 15)))
    refine ⟨max N_D0 M, fun S hS hD => theorem_D0_explicit ((le_max_left _ _).trans hS) ?_⟩
    have hSM : M ≤ S.card := (le_max_right _ _).trans hS
    have hpow_ge : (C_D0 : ℝ) * K ^ 15 ≤ (S.card : ℝ) ^ (23 - 15 * α) := hM S.card hSM
    have hn_nonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hn_pos : (0 : ℝ) < S.card := by
      have h1 : 0 < S.card :=
        Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15)
          (N_D0_ge.trans ((le_max_left _ _).trans hS))
      exact_mod_cast h1
    have hD15 : (defects S : ℝ) ^ 15 ≤ K ^ 15 * (S.card : ℝ) ^ (15 * α) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 15
      rw [mul_pow, ← Real.rpow_natCast ((S.card : ℝ) ^ α) 15, ← Real.rpow_mul hn_nonneg] at h1
      have hmul : α * (15 : ℕ) = 15 * α := by push_cast; ring
      rwa [hmul] at h1
    have hreal : (C_D0 : ℝ) * (defects S : ℝ) ^ 15 ≤ (S.card : ℝ) ^ 23 := by
      have hC0 : (0 : ℝ) ≤ C_D0 := Nat.cast_nonneg _
      have h15a_nonneg : (0 : ℝ) ≤ (S.card : ℝ) ^ (15 * α) := Real.rpow_nonneg hn_nonneg _
      calc
        (C_D0 : ℝ) * (defects S : ℝ) ^ 15
            ≤ (C_D0 : ℝ) * (K ^ 15 * (S.card : ℝ) ^ (15 * α)) :=
              mul_le_mul_of_nonneg_left hD15 hC0
        _ = ((C_D0 : ℝ) * K ^ 15) * (S.card : ℝ) ^ (15 * α) := by ring
        _ ≤ (S.card : ℝ) ^ (23 - 15 * α) * (S.card : ℝ) ^ (15 * α) :=
              mul_le_mul_of_nonneg_right hpow_ge h15a_nonneg
        _ = (S.card : ℝ) ^ ((23 - 15 * α) + 15 * α) := (Real.rpow_add hn_pos _ _).symm
        _ = (S.card : ℝ) ^ (23 : ℕ) := by
              have hexp : (23 - 15 * α) + 15 * α = (23 : ℕ) := by norm_num
              rw [hexp, Real.rpow_natCast]
    exact_mod_cast hreal

/-- Concrete rational-exponent corollary at `α = 153 / 100 = 1.53` (strictly exceeding
Theorem C's `1.5001`): pure-`ℕ` proof with explicit threshold `max N_D0 (C_D0 ^ 20)`. -/
theorem theorem_D0_exp_153 :
    ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card →
      defects S ^ 100 ≤ S.card ^ 153 → Conclusion S := by
  refine ⟨max N_D0 (C_D0 ^ 20), fun S hS hD => theorem_D0_explicit ((le_max_left _ _).trans hS) ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  have hC20 : C_D0 ^ 20 ≤ S.card := (le_max_right _ _).trans hS
  calc
    (C_D0 * defects S ^ 15) ^ 20 = C_D0 ^ 20 * (defects S ^ 100) ^ 3 := by ring
    _ ≤ S.card * (S.card ^ 153) ^ 3 := Nat.mul_le_mul hC20 (Nat.pow_le_pow_left hD 3)
    _ = (S.card ^ 23) ^ 20 := by ring

#print axioms theorem_D0_little_o_pow
#print axioms theorem_D0_little_o
#print axioms theorem_D0_fixed_alpha
#print axioms theorem_D0_exp_153

end Orchard.RealRows.TheoremC
