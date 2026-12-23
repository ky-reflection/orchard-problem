import research.translation.SparsePencil
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

open Filter Topology
variable {P : ℕ → Finset Point}

theorem parent_count (S : Finset Point) (H : Finset Homogeneous) :
    holes S H + (retained S H).card = H.card := by
  have e := card_sdiff_add_card_inter H (S.image lift)
  rwa [inter_comm,← retained_image,card_image_of_injective _ lift_one] at e

theorem counts (S : Finset Point) (H : Finset Homogeneous) :
    H.card + outside S H = S.card + holes S H := by
  have h : outside S H + (retained S H).card = S.card := outside_count S H
  have := parent_count S H
  omega

theorem incidence_bound (S : Finset Point) (par : Parent H) :
    incidence H (external S H) ≤ destruction S H + (cost S H+1)^2 := by
  apply (incidence_loss S par).2.trans
  rw [Nat.choose_two_right,cost]
  have b := Nat.mul_le_mul_left (outside S H) (Nat.sub_le (outside S H) 1)
  nlinarith [Nat.div_le_self (outside S H * (outside S H - 1)) 2]

def mass (S : Finset Point) := incidence (model S) (external S (model S))
def ratio (S : Finset Point) : ℝ := (mass S : ℝ)/S.card

theorem ratio_bound (hn : 0 < S.card) (p : Parent (model S))
    (e : weight S = cost S (model S)) :
    |ratio S - lossRatio S| ≤ (relative S)^2 := by
  have z : 0 < (S.card:ℝ) := by exact_mod_cast hn
  rw [ratio,lossRatio,relative,div_pow,scale,Real.sq_sqrt z.le,← sub_div,abs_div,
    abs_of_pos z,div_le_div_iff_of_pos_right z,e]
  have u : (destruction S (model S):ℝ) ≤ mass S := by
    exact_mod_cast (incidence_loss S p).1
  rw [abs_of_nonneg (sub_nonneg.mpr u),sub_le_iff_le_add']
  exact_mod_cast incidence_bound S p

theorem incidence_limit (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i) - 6*ratio (P i)) atTop (𝓝 0) := by
  obtain ⟨N,h⟩ := model_control
  have l := (relative_limit sizes small).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at l
  have gap : Tendsto (fun i => ratio (P i) - lossRatio (P i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (Eventually.of_forall fun i => abs_nonneg _) ?_
    filter_upwards [sizes.eventually (eventually_ge_atTop N),
      small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a b
    obtain ⟨n,d,e,_⟩ := h _ a (le_of_lt b)
    exact ratio_bound n d.1 e
  have a := (loss_limit sizes small).sub (gap.const_mul 6)
  simp only [mul_zero,sub_zero] at a
  exact a.congr (fun i => by ring)

theorem incidence_iff (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i)) atTop (𝓝 0) ↔
    Tendsto (fun i => ratio (P i)) atTop (𝓝 0) := by
  have e := incidence_limit sizes small
  constructor
  · intro h
    have u := (h.sub e).div_const 6
    simpa only [sub_sub_cancel,zero_sub,sub_zero,zero_div,
      mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] using u
  intro h
  simpa only [sub_add_cancel,mul_zero,add_zero] using e.add (h.const_mul 6)

end Spectrum
end Orchard.RealRows.TheoremC
