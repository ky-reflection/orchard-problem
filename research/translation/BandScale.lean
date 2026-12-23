import research.translation.BandModels
import research.translation.BandProduct
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {n w : ℕ → ℕ} {β : ℝ}

/-- Work with (n+w)/w². This is the size before the adjustment by
three sites for each exterior point. -/
structure Regime (n w : ℕ → ℕ) (β : ℝ) : Prop where
  pos : 0 < β
  grows : Tendsto (fun i => (w i:ℝ)) atTop atTop
  ratio : Tendsto (fun i => ((n i:ℝ)+w i)/(w i:ℝ)^2) atTop (𝓝 β)

theorem regime {L : ℝ} (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L)) :
    Regime n w (1/L^2) := by
  have c : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have z : Tendsto (fun i => (w i:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((Real.tendsto_sqrt_atTop.comp c).const_mul_atTop (show 0 < L/2 by linarith))
    filter_upwards [hw.eventually (lt_mem_nhds (show L/2 < L by linarith)),
      c.eventually (eventually_gt_atTop 0)] with i h e
    exact ((lt_div_iff₀ (Real.sqrt_pos.mpr e)).mp h).le
  refine ⟨by positivity,z,?_⟩
  have k := ((tendsto_const_nhds (x := (1:ℝ))).div (hw.pow 2) (by positivity)).add (z.const_div_atTop 1)
  rw [add_zero] at k
  apply k.congr'
  filter_upwards [z.eventually (eventually_gt_atTop 0)] with i h
  rw [Pi.div_apply,div_pow,Real.sq_sqrt (by positivity)]
  rw [div_div_eq_mul_div,one_mul,add_div]
  field_simp

namespace Regime
variable (g : Regime n w β)
include g

theorem large : ∀ᶠ i in atTop, 0 < w i ∧ 6*w i < n i ∧ 27 ≤ n i := by
  have l := (g.grows.const_div_atTop 7).eventually_lt g.ratio g.pos
  filter_upwards [l,g.grows.eventually (eventually_gt_atTop 10)] with i a b
  have pos : 0 < (w i:ℝ) := by linarith
  have k : 10 < w i := by exact_mod_cast b
  have e : 6*(w i:ℝ) < n i := by
    rw [sq,← div_div,div_lt_div_iff_of_pos_right pos,lt_div_iff₀ pos] at a
    linarith
  have v : 6*w i < n i := by exact_mod_cast e
  omega

theorem small_marks (C₀ : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ i in atTop, ∀ k : ℕ, k^36 ≤ C₀*(n i+w i)^17 → (k:ℝ) < δ*w i := by
  have h := (g.ratio.pow 17).const_mul (C₀:ℝ)
  have u := h.mul ((g.grows.const_div_atTop 1).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (show (0:ℝ) < δ^36 by positivity)),g.large] with i a b
  intro k hk
  have z : 0 < (w i:ℝ) := by exact_mod_cast b.1
  have y : (k:ℝ)^36 ≤ C₀*((n i:ℝ)+w i)^17 := by exact_mod_cast hk
  have l : (k:ℝ)^36 < (δ*w i)^36 := by
    apply lt_of_le_of_lt y
    rw [mul_pow,← div_lt_iff₀ (by positivity : 0 < (w i:ℝ)^36)]
    apply lt_of_eq_of_lt _ a
    field_simp
  exact lt_of_not_ge fun e => l.not_ge (pow_le_pow_left₀ (by positivity) e _)

theorem sizes (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun i => (size p q (n i+w i):ℝ)/w i) atTop
      (𝓝 (Real.sqrt (β/(36*p*q)))) := by
  let K := 36*p*q
  have kp : 0 < (K:ℝ) := by unfold K; positivity
  have h := (g.ratio.div_const (K:ℝ)).sqrt
  have h' := h.add (g.grows.const_div_atTop 1)
  rw [add_zero] at h'
  change Tendsto _ _ (𝓝 (Real.sqrt (β / (36*(p:ℝ)*q))))
  have eq : (K:ℝ) = 36*(p:ℝ)*q := by unfold K; push_cast; rfl
  rw [← eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · filter_upwards [g.large] with i a
    have z : 0 < (w i:ℝ) := by exact_mod_cast a.1
    have b := (approx (N := n i+w i) hp hq).1.le
    rw [Real.sqrt_le_iff,div_pow]
    refine ⟨by positivity,?_⟩
    field_simp
    rw [eq]
    exact_mod_cast b
  filter_upwards [g.large] with i a
  have z : 0 < (w i:ℝ) := by exact_mod_cast a.1
  let t := ((n i+w i)/K).sqrt
  have b : t^2*K ≤ n i+w i := by
    rw [sq]; exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  change ((t+1:ℕ):ℝ)/w i ≤ _
  push_cast
  rw [add_div]
  apply add_le_add_left
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  field_simp
  exact_mod_cast b

end Regime

end Spectrum.Band
end Orchard.RealRows.TheoremC
