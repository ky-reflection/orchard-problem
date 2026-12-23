import research.translation.CanonicalWeight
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
variable {P : ℕ → Finset Point}

theorem relative_limit (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => relative (P i)) atTop (𝓝 0) := by
  obtain ⟨N,h⟩ := model_control
  have l : Tendsto (fun i => scale (P i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp sizes)
  have upper := ((tendsto_inv_atTop_zero.comp l).add small).const_mul (2509:ℝ)
  simp only [zero_add,mul_zero,Function.comp_def] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun i => by unfold relative scale; positivity
  filter_upwards [sizes.eventually (eventually_ge_atTop N),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a b
  exact (h _ a (le_of_lt b)).2.2.2

/-- Unconditional reduction to the *union* of destroyed lines. -/
theorem loss_limit (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i) - 6*lossRatio (P i)) atTop (𝓝 0) := by
  obtain ⟨N,h⟩ := model_control
  have l := ((relative_limit sizes small).pow 2).const_mul (50:ℝ)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at l
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun i => abs_nonneg _) ?_
  filter_upwards [sizes.eventually (eventually_ge_atTop N),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a b
  obtain ⟨n,d,e,_⟩ := h _ a (le_of_lt b)
  exact remainder_bound n d.1 e

theorem quantization_iff (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i)) atTop (𝓝 0) ↔
    Tendsto (fun i => lossRatio (P i)) atTop (𝓝 0) := by
  have e := loss_limit sizes small
  constructor
  · intro h
    have u := (h.sub e).div_const 6
    simpa only [sub_sub_cancel,zero_sub,sub_zero,zero_div,
      mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] using u
  intro h
  simpa only [sub_add_cancel,mul_zero,add_zero] using e.add (h.const_mul 6)

theorem readout (h : Tendsto (fun i => error (P i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, (weight (P i) : ℤ) =
      round (2*(defects (P i):ℝ)/(P i).card) - 2 := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i e
  exact rounding e

theorem loss_ratio_le {C : ℝ} (hn : 0 < S.card)
    (e : weight S = cost S (model S)) (cap : Cap S (model S) k)
    (b : (k:ℝ) ≤ C*scale S) : lossRatio S ≤ C*relative S := by
  have h := lost_le (retained_subset S (model S)) cap
  have l : (S \ retained S (model S)).card ≤ weight S + 1 := by
    have := card_sdiff_add_card_eq_card (retained_subset S (model S))
    have := outside_count S (model S)
    unfold cost outside at e
    omega
  have a : (destruction S (model S):ℝ) ≤ (weight S+1:ℝ)*k := by
    unfold destruction
    exact_mod_cast h.trans (Nat.mul_le_mul_right k l)
  have z := scale_pos hn
  have t : (S.card : ℝ) = scale S * scale S := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  rw [lossRatio,relative,t,div_mul_eq_div_div,← mul_div_assoc,div_le_div_iff_of_pos_right z,
    div_le_iff₀ z]
  exact a.trans ((mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ weight S+1)).trans
    (by apply le_of_eq; ring))

/-- The only projection hypothesis is an eventual square-root upper bound
on the number of retained triple lines through each actual outsider. -/
theorem quantization_of_cap (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0))
    {C : ℝ} (cap : ∀ᶠ i in atTop, ∃ k : ℕ, Cap (P i) (model (P i)) k ∧ (k:ℝ) ≤ C*scale (P i)) :
    Tendsto (fun i => error (P i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, (weight (P i):ℤ) = round (2*(defects (P i):ℝ)/(P i).card)-2 := by
  suffices u : Tendsto (fun i => lossRatio (P i)) atTop (𝓝 0) by
    have l := (quantization_iff sizes small).mpr u
    exact ⟨l,readout l⟩
  obtain ⟨N,h⟩ := model_control
  have l := (relative_limit sizes small).const_mul C
  rw [mul_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun i => by unfold lossRatio; positivity) ?_
  filter_upwards [sizes.eventually (eventually_ge_atTop N),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),cap] with i a b d
  obtain ⟨n,_,e,_⟩ := h _ a (le_of_lt b)
  obtain ⟨k,hk,l⟩ := d
  exact loss_ratio_le n e hk l
#print axioms quantization_iff
#print axioms quantization_of_cap

end Spectrum

end Orchard.RealRows.TheoremC
