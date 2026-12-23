import research.translation.ScalarRecovery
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

theorem squeeze_power {u v : ℕ → ℝ} {d : ℕ} (_hd : 0 < d)
    (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 ≤ u i ∧ u i ^ d ≤ v i) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => h.mono fun i b => ha.trans_le b.1,fun b hb => ?_⟩
  filter_upwards [h,hv.eventually (gt_mem_nhds (pow_pos hb d))] with i a e
  exact lt_of_not_ge fun k => (not_lt_of_ge (pow_le_pow_left₀ hb.le k d)) (a.2.trans_lt e)

/-- No bound on the number of holes beyond subcriticality is needed. -/
theorem cube_outside (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 0))
    (he : Tendsto (fun i => ((external (P i) (model (P i))).card:ℝ)^3 / (P i).card)
      atTop (𝓝 0)) : Tendsto (fun i => error (P i)) atTop (𝓝 0) := by
  obtain ⟨sp,h⟩ := canonical_sparse hn hd
  apply (incidence_iff hn hd).mpr
  have l := he.const_mul 16384
  rw [mul_zero] at l
  apply squeeze_power (show 0 < 3 by decide) l
  filter_upwards [sp.2.1,h,hn.eventually (eventually_ge_atTop 1)] with i a b n
  refine ⟨by unfold ratio; positivity,?_⟩
  let E := external (P i) (model (P i))
  have m : (mass (P i):ℝ)^3 ≤ 4096*(E.card:ℝ)^3*(2*((P i).card:ℝ))^2 := by
    exact_mod_cast (incidence_cube a.1 a.2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2))
  have z : (0:ℝ) < (P i).card := by exact_mod_cast (show 0 < (P i).card from n)
  rw [ratio,div_pow,div_le_iff₀ (pow_pos z 3)]
  apply m.trans
  apply le_of_eq
  unfold E
  field_simp
  ring

def cubeDefect (S : Finset Point) : ℝ := (defects S:ℝ)^3 / (S.card:ℝ)^4

theorem subcritical_of_cube (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => cubeDefect (P i)) atTop (𝓝 0)) :
    Tendsto (fun i => normalized (P i)) atTop (𝓝 0) := by
  apply squeeze_power (show 0 < 3 by decide) hd
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i n
  have z : (1:ℝ) ≤ (P i).card := by exact_mod_cast n
  have b : 1 ≤ scale (P i) := Real.one_le_sqrt.mpr z
  have e : scale (P i)^2 = (P i).card := Real.sq_sqrt (by positivity)
  refine ⟨by unfold normalized scale; positivity,?_⟩
  rw [normalized,cubeDefect,div_pow,mul_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ _ 3,pow_succ (scale _) 2,e]
  gcongr
  exact le_mul_of_one_le_right (by positivity) b

theorem outside_cube_bound (hn : 0 < S.card) (par : NearParent S H) :
    ((external S H).card:ℝ)^3 / S.card ≤
      (4*1254^3:ℝ)*((S.card:ℝ)⁻¹ + cubeDefect S) := by
  have z : (0:ℝ) < S.card := by exact_mod_cast hn
  have u := div_nonneg (Nat.cast_nonneg (α := ℝ) (defects S)) z.le
  have b : (budget S:ℝ) ≤ 1 + (defects S:ℝ)/S.card := by
    rw [← real_ceiling hn,Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_right u) (by rw [add_comm]; exact (Nat.ceil_lt_add_one u).le)
  have t : (external S H).card ≤ 1254*budget S := by
    apply le_trans _ par.2
    rw [ext_card,edits_eq,outside]
    omega
  have v : ((external S H).card:ℝ) ≤ 1254*(1+(defects S:ℝ)/S.card) :=
    (show ((external S H).card:ℝ) ≤ 1254*(budget S:ℝ) by exact_mod_cast t).trans
      (mul_le_mul_of_nonneg_left b (by norm_num))
  have aux (x : ℝ) (h : 0 ≤ x) : (1+x)^3 ≤ 4*(1+x^3) := by
    nlinarith only [mul_nonneg (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) h) (sq_nonneg (x-1))]
  rw [div_le_iff₀ z]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) v 3).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (aux _ u) (by norm_num : (0:ℝ) ≤ 1254^3)).trans
  apply le_of_eq
  unfold cubeDefect
  field_simp

/-- Unconditional quantization and canonical readout for D³ = o(n⁴). -/
theorem cube_quantization (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => (defects (P i):ℝ)^3 / ((P i).card:ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun i => error (P i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, (weight (P i):ℤ) = round (2*(defects (P i):ℝ)/(P i).card)-2 := by
  have small := subcritical_of_cube hn hd
  suffices l : Tendsto (fun i => error (P i)) atTop (𝓝 0) from ⟨l,readout l⟩
  apply cube_outside hn small
  obtain ⟨N,h⟩ := theorem_C_plus
  have u : Tendsto (fun i => ((P i).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have v := ((tendsto_inv_atTop_zero.comp u).add hd).const_mul (4*1254^3:ℝ)
  rw [zero_add,mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (max N (60000^3))),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a b
  have n := (le_max_right _ _).trans a
  have pos : 0 < (P i).card := by omega
  have hr := normalized_range pos (le_of_lt b)
  obtain ⟨H,d,_⟩ := (h (P i) ((le_max_left _ _).trans a) hr).1
  rw [model_eq (by omega) (decode_near n hr d).1]
  exact outside_cube_bound pos d

#print axioms cube_quantization

end Spectrum
end Orchard.RealRows.TheoremC
