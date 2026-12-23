import research.translation.BandScale
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {n w : ℕ → ℕ} {β : ℝ}

theorem Regime.products (g : Regime n w β) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (small : β*q/(4*p) < 1) :
    ∃ d e : ℕ → ℕ,
      Tendsto (fun i => (e i:ℝ)/w i) atTop (𝓝 0) ∧
      Tendsto (fun i => ((d i:ℝ)/w i)^2) atTop (𝓝 (β*q/(4*p))) ∧
      ∀ᶠ i in atTop, 0 < d i ∧ d i+2*e i ≤ w i ∧
        ∃ l, 4*l*d i+3*e i=n i+w i := by
  let s (i : ℕ) := size p q (n i+w i)
  let a := Real.sqrt (β/(36*p*q))
  have c := g.pos
  have ap : 0 < a := by unfold a; positivity
  have sl : Tendsto (fun i => (s i:ℝ)/w i) atTop (𝓝 a) := g.sizes _ _ hp hq
  have big : ∀ᶠ i in atTop, 8 ≤ s i := by
    filter_upwards [(sl.pos_mul_atTop ap g.grows).eventually (eventually_ge_atTop 8),g.large]
      with i b h
    have u : 0 < (w i:ℝ) := by exact_mod_cast h.1
    rw [div_mul_cancel₀ _ u.ne'] at b
    exact_mod_cast b
  have ex (i : ℕ) : ∃ t e l : ℕ, 8 ≤ s i →
      4*l*(3*q*(s i+(t+1))+1)+3*e=n i+w i ∧ t^2 ≤ 4*s i ∧ e ≤ 72*p*q*(t+1) := by
    by_cases k : 8 ≤ s i
    · obtain ⟨t,e,l,h⟩ := crossing hp hq k
      exact ⟨t,e,l,fun _ => h⟩
    exact ⟨0,0,0,fun h => (k h).elim⟩
  choose t e l h using ex
  let d (i : ℕ) := 3*q*(s i+(t i+1))+1
  have inv := g.grows.const_div_atTop 1
  have tl : Tendsto (fun i => (t i:ℝ)/w i) atTop (𝓝 0) := by
    have u := (((sl.const_mul 4).mul inv).sqrt)
    rw [mul_zero,Real.sqrt_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [big,g.large] with i b v
    have z : 0 < (w i:ℝ) := by exact_mod_cast v.1
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    field_simp
    exact_mod_cast (h i b).2.1
  have el : Tendsto (fun i => (e i:ℝ)/w i) atTop (𝓝 0) := by
    have u := (tl.add inv).const_mul (72*(p:ℝ)*q)
    rw [add_zero,mul_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [big,g.large] with i b v
    have z : 0 < (w i:ℝ) := by exact_mod_cast v.1
    rw [← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right z]
    exact_mod_cast (h i b).2.2
  have dl : Tendsto (fun i => (d i:ℝ)/w i) atTop (𝓝 (3*q*a)) := by
    have u := ((sl.add (tl.add inv)).const_mul (3*(q:ℝ))).add inv
    simp only [add_zero] at u
    apply u.congr
    intro i
    unfold d
    push_cast
    ring
  have eq : (3*q*a)^2 = β*q/(4*p) := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨d,e,el,by rw [← eq]; exact dl.pow 2,?_⟩
  have v : 3*q*a < 1 := by rw [← eq] at small; nlinarith
  have k := dl.add (el.const_mul 2)
  rw [mul_zero,add_zero] at k
  filter_upwards [big,g.large,k.eventually_le_const v] with i b m u
  have z : 0 < (w i:ℝ) := by exact_mod_cast m.1
  rw [← mul_div_assoc,← add_div,div_le_one z] at u
  exact ⟨Nat.succ_pos _,by exact_mod_cast u,l i,(h i b).1⟩

end Spectrum.Band
end Orchard.RealRows.TheoremC
