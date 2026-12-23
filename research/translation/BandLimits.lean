import research.translation.BandRatios
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

def value (n w : ℕ) (S : Finset Point) : ℝ := shift n w (defects S)/(w:ℝ)^2

def spectrum (n w : ℕ) : Set ℝ :=
  {x | ∃ S, Realized n w S ∧ x = value n w S}

variable {n w : ℕ → ℕ} {β ε : ℝ}
namespace Regime
variable (g : Regime n w β)
include g

theorem noise (C₀ : ℕ) (h : 0 < ε) :
    ∀ᶠ i in atTop, ∀ k : ℕ, k^36 ≤ C₀*(n i+w i)^17 →
      12*(w i:ℝ)+6+6*(w i:ℝ)*k < ε*(w i:ℝ)^2 := by
  filter_upwards [g.small_marks C₀ (show 0 < ε/12 by positivity),
    g.grows.eventually_gt_atTop (36/ε),g.large] with i b a v
  intro k hk
  have u : (1:ℝ) ≤ w i := by exact_mod_cast (show 1 ≤ w i from v.1)
  have z : 0 < (w i:ℝ) := by linarith
  have p := mul_lt_mul_of_pos_left ((div_lt_iff₀ h).mp a) z
  have t := mul_lt_mul_of_pos_left (b k hk) z
  nlinarith only [p,t,u]

theorem upper (h : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ spectrum (n i) (w i), -ε < x ∧ x < 1+ε := by
  obtain ⟨C₀,u⟩ := uniform
  filter_upwards [g.noise C₀ h,g.large] with i a m
  rintro _ ⟨S,b,rfl⟩
  obtain ⟨k,c,l,r⟩ := outer u b
  have z : 0 < (w i:ℝ)^2 := pow_pos (by exact_mod_cast m.1) _
  unfold value
  rw [lt_div_iff₀ z,div_lt_iff₀ z]
  constructor <;> linarith only [l,r,a k c,Nat.cast_nonneg (α := ℝ) (w i)]

theorem sample (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (small : β*q/(4*p) < 1) (h : 0 < ε) :
    ∀ᶠ i in atTop, ∃ x ∈ spectrum (n i) (w i), |x-(1-β*q/(4*p))| < ε := by
  obtain ⟨C₀,u⟩ := uniform
  obtain ⟨d,e,el,dl,params⟩ := g.products p q hp hq small
  filter_upwards [params,g.large,g.noise C₀ (show 0 < ε/3 by positivity),
    el.eventually (gt_mem_nhds (show 0 < ε/12 by positivity)),
    (Metric.tendsto_nhds.mp dl) (ε/3) (by positivity)] with i b m a se sd
  obtain ⟨hd,dr,l,prod⟩ := b
  obtain ⟨S,hs,k,j,c,eq,W⟩ := inner u hd m.2.1 prod dr
  refine ⟨value (n i) (w i) S,⟨S,hs,rfl⟩,?_⟩
  have z : 0 < (w i:ℝ) := by exact_mod_cast m.1
  have z2 : 0 < (w i:ℝ)^2 := by positivity
  rw [Real.dist_eq,div_pow,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ z2,div_lt_iff₀ z2] at sd
  have sm := mul_lt_mul_of_pos_right ((div_lt_iff₀ z).mp se) z
  have jm := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_pow,Nat.cast_sub (by omega : 2*e i ≤ w i)] at jm
  push_cast at jm
  unfold Window at W
  rw [hs.1] at W
  unfold value
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ z2,div_lt_iff₀ z2]
  constructor <;> linarith only [sd.1,sd.2,W.1,W.2,jm,a k c,sm,
    sq_nonneg (e i:ℝ),Nat.cast_nonneg (α := ℝ) (w i)]

end Regime

end Spectrum.Band
end Orchard.RealRows.TheoremC
