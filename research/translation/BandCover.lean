import research.translation.BandLimits
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {β ε : ℝ} {n w : ℕ → ℕ}

theorem slopes (hb : 0 < β) (h : 0 < ε) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ β*q/(4*p) < 1 ∧ |1-β*q/(4*p)-x| < ε := by
  let a := max 0 (1-x-ε)
  let b := min 1 (1-x+ε)
  have v : a < b := by
    unfold a b
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith [hx.1,hx.2]
  obtain ⟨r,l,u⟩ := exists_rat_btwn (show 4*a/β < 4*b/β from
    (div_lt_div_iff_of_pos_right hb).mpr (by linarith))
  have p : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have rp : 0 < (r:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hb.le) l
  have z : 0 < (r.num:ℝ) := by
    rw [Rat.cast_def,lt_div_iff₀ p] at rp
    linarith
  have eq : β*(r.num.natAbs:ℝ)/(4*r.den) = (r:ℝ)*β/4 := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos z,Rat.cast_def]
    field_simp
  have k : a < (r:ℝ)*β/4 := by linarith [(div_lt_iff₀ hb).mp l]
  have j : (r:ℝ)*β/4 < b := by linarith [(lt_div_iff₀ hb).mp u]
  refine ⟨r.den,r.num.natAbs,r.den_pos,?_,?_⟩
  · have n : 0 < (r.num.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos z]; exact z
    exact_mod_cast n
  rw [eq]
  exact ⟨j.trans_le (min_le_left _ _),abs_lt.mpr ⟨by linarith [j.trans_le (min_le_right _ _)],
    by linarith [(le_max_right _ _).trans_lt k]⟩⟩

theorem Regime.pointwise (g : Regime n w β) (h : 0 < ε) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ i in atTop, ∃ y ∈ spectrum (n i) (w i), dist x y < ε := by
  obtain ⟨p,q,a,b,c,d⟩ := slopes g.pos (half_pos h) x hx
  filter_upwards [g.sample p q a b c (half_pos h)] with i e
  obtain ⟨y,m,u⟩ := e
  refine ⟨y,m,?_⟩
  rw [Real.dist_eq,abs_lt]
  rw [abs_lt] at d u
  constructor <;> linarith

theorem Regime.cover (g : Regime n w β) (h : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ spectrum (n i) (w i), dist x y < ε := by
  let U := fun x : ℝ => Metric.ball x (ε/2)
  have sub : Set.Icc (0:ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0:ℝ) 1, U x :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self (half_pos h)⟩
  obtain ⟨T,t,fin,c⟩ := isCompact_Icc.elim_finite_subcover_image
    (c := U) (fun _ _ => Metric.isOpen_ball) sub
  have u : ∀ᶠ i in atTop, ∀ z ∈ T, ∃ y ∈ spectrum (n i) (w i), dist z y < ε/2 :=
    (eventually_all_finite fin).mpr fun z hz => g.pointwise (half_pos h) z (t hz)
  filter_upwards [u] with i a
  intro x hx
  obtain ⟨z,hz,v⟩ := Set.mem_iUnion₂.mp (c hx)
  obtain ⟨y,hy,d⟩ := a z hz
  exact ⟨y,hy,(dist_triangle x z y).trans_lt (by linarith [Metric.mem_ball.mp v])⟩

def Covers (A : Set ℝ) (ε : ℝ) :=
  (∀ x ∈ A, ∃ y ∈ Set.Icc (0:ℝ) 1, dist x y < ε) ∧
  (∀ y ∈ Set.Icc (0:ℝ) 1, ∃ x ∈ A, dist y x < ε)

theorem Regime.both (g : Regime n w β) (h : 0 < ε) :
    ∀ᶠ i in atTop, Covers (spectrum (n i) (w i)) ε := by
  filter_upwards [g.upper h,g.cover h] with i u c
  refine ⟨?_,c⟩
  intro x hx
  obtain ⟨l,r⟩ := u x hx
  rcases lt_or_ge x 0 with v|v
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  rcases lt_or_ge 1 x with t|t
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  exact ⟨x,⟨v,t⟩,by rwa [dist_self]⟩

theorem limit_of_covers {A : ℕ → Set ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, Covers (A i) ε) :
    (∀ᶠ i in atTop, (A i).Nonempty) ∧
    Tendsto (fun i => Metric.hausdorffDist (A i) (Set.Icc 0 1)) atTop (𝓝 0) := by
  constructor
  · filter_upwards [h 1 zero_lt_one] with i k
    obtain ⟨x,hx,_⟩ := k.2 0 ⟨le_rfl,zero_le_one⟩
    exact ⟨x,hx⟩
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [h _ (half_pos p)] with i a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg]
  apply lt_of_le_of_lt _ (half_lt_self p)
  apply Metric.hausdorffDist_le_of_mem_dist (half_pos p).le
  · intro x hx
    obtain ⟨y,hy,d⟩ := a.1 x hx
    exact ⟨y,hy,d.le⟩
  intro x hx
  obtain ⟨y,hy,d⟩ := a.2 x hx
  exact ⟨y,hy,d.le⟩

end Spectrum.Band
end Orchard.RealRows.TheoremC
