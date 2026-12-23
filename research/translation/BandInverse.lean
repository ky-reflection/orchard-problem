import research.translation.CriticalBand
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {P : ℕ → Finset Point} {L : ℝ}

theorem bounded_range {S : Finset Point} (hp : 0 < S.card) {c : ℝ}
    (big : c^10000 ≤ S.card) (h : normalized S ≤ c) : InRange S := by
  have p : 0 < (S.card:ℝ) := by exact_mod_cast hp
  have k := (div_le_iff₀ (mul_pos p (scale_pos hp))).mp h
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) k 10000
  rw [mul_pow,mul_pow,show scale S^10000 = (S.card:ℝ)^5000 by
    rw [show 10000 = 2*5000 by decide,pow_mul,scale,Real.sq_sqrt p.le]] at b
  apply_mod_cast (show (defects S:ℝ)^10000 ≤ (S.card:ℝ)^15001 from b.trans ?_)
  rw [← pow_add,show 10000+5000 = 15000 by decide,pow_succ' (S.card:ℝ) 15000]
  exact mul_le_mul_of_nonneg_right big (by positivity)

theorem error_bound {S : Finset Point} (hn : 0 < S.card)
    (d : decodes S (model S)) (e : weight S = cost S (model S))
    {k : ℕ} (cap : Cap S (model S) k) (b : (k:ℝ) ≤ 2*scale S) :
    |error S| ≤ 50*(relative S)^2+12*relative S := by
  have l : 0 ≤ lossRatio S := by unfold lossRatio; positivity
  have u := loss_ratio_le hn e cap b
  have a := remainder_bound hn d.1 e
  rw [abs_le] at a ⊢
  constructor <;> linarith

theorem controlled (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ᶠ i in atTop, decodes (P i) (model (P i)) ∧ |error (P i)| ≤ M := by
  obtain ⟨N,h⟩ := theorem_C_plus
  obtain ⟨K,u⟩ := ray_saving 1
  let c := |L|+1
  let R := 2509*(1+c)
  have s : Tendsto (fun i => scale (P i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have j : Tendsto (fun i => ((P i).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨50*R^2+12*R,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop N),hn.eventually (eventually_ge_atTop (60000^3)),
    hn.eventually (eventually_ge_atTop (2*K)),s.eventually (eventually_ge_atTop 1),
    j.eventually (eventually_ge_atTop (c^10000)),
    hd.eventually_le_const (show L < c by unfold c; linarith [le_abs_self L])] with i a b n y q z
  have p : 0 < (P i).card := by omega
  have r := bounded_range p q z
  obtain ⟨H,d,_⟩ := (h _ a r).1
  obtain ⟨v,e,l⟩ := decode_near b r d
  have eq := model_eq (by omega) v
  have t := v.2
  rw [edits_eq] at t
  have j := counts (P i) H
  unfold holes outside at j
  have m : K ≤ H.card := by omega
  have f : H.card ≤ 2*(P i).card := by omega
  have cap : Cap (P i) H ⌊Real.sqrt H.card⌋₊ := by
    intro x hx
    apply (card_le_card (deletion v.1 hx).1).trans
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    have a := u _ m v.1 x (ext_not hx)
    rw [one_mul] at a
    exact_mod_cast a
  have vb : decodes (P i) (model (P i)) := eq.symm ▸ v
  have lb := error_bound p vb (by rw [eq,e]) (k := ⌊Real.sqrt H.card⌋₊)
    (by rw [eq]; exact cap) ((Nat.floor_le (Real.sqrt_nonneg _)).trans (sqrt_half f))
  have le : relative (P i) ≤ R :=
    (relative_bound p l).trans (mul_le_mul_of_nonneg_left
      (add_le_add (inv_le_one_of_one_le₀ y) z) (by norm_num))
  exact ⟨vb,lb.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold relative; positivity) le 2) (by norm_num))
      (mul_le_mul_of_nonneg_left le (by norm_num)))⟩

theorem weight_limit (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 L)) :
    Tendsto (fun i => (weight (P i):ℝ)/scale (P i)) atTop (𝓝 (2*L)) := by
  obtain ⟨M,h⟩ := controlled hn hd
  have s : Tendsto (fun i => scale (P i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have l : Tendsto (fun i => error (P i)/scale (P i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (s.const_div_atTop (-M))
      (s.const_div_atTop M) ?_ ?_
    · exact h.mono fun i a => div_le_div_of_nonneg_right (abs_le.mp a.2).1 (Real.sqrt_nonneg _)
    exact h.mono fun i a => div_le_div_of_nonneg_right (abs_le.mp a.2).2 (Real.sqrt_nonneg _)
  have a := ((hd.const_mul 2).sub l).sub (s.const_div_atTop 2)
  rw [sub_zero,sub_zero] at a
  apply a.congr
  intro i
  unfold normalized error
  rw [div_mul_eq_div_div]
  ring

end Spectrum.Band
end Orchard.RealRows.TheoremC
