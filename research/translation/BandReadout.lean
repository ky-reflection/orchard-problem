import research.translation.CriticalSpectrum
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

/-- A correction to the argument of nearest-integer rounding. -/
def decode (f : ℝ → ℝ) (S : Finset Point) : ℤ :=
  round (2*(defects S:ℝ)/S.card + f (normalized S))-2

def Adjusted (f : ℝ → ℝ) (L : ℝ) : Prop := ∀ P : ℕ → Finset Point,
  Tendsto (fun i => (P i).card) atTop atTop →
  Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) →
  ∀ᶠ i in atTop, (weight (P i):ℤ) = decode f (P i)

def Reads (c : ℝ) := Adjusted (fun x => c*x^2)

theorem decoder (S : Finset Point) (f : ℝ → ℝ) :
    (weight S:ℤ) = decode f S ↔
      -(1/2) ≤ error S+f (normalized S) ∧ error S+f (normalized S) < 1/2 := by
  unfold decode error
  rw [eq_sub_iff_add_eq,eq_comm,round_eq_iff,Set.mem_Ico]
  push_cast
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

variable {c L : ℝ}

theorem read_inside (lp : 0 < L) (hc : c ≤ 2) (s : (4-c)*(L/2)^2 < 1/2) :
    Reads c L := by
  intro P hn hd
  let ε := (1/2-(4-c)*(L/2)^2)/3
  have pos : 0 < ε := by unfold ε; linarith
  have h := ((hd.pow 2).const_mul c)
  filter_upwards [bounds lp hn hd pos,Metric.tendsto_nhds.mp h ε pos] with i a b
  rw [decoder]
  rw [Real.dist_eq,abs_lt] at b
  have u : c*(L/2)^2 ≤ (4-c)*(L/2)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold ε at a b pos
  constructor <;> linarith only [a.1,a.2,b.1,b.2,pos,u]

theorem bad_point {b ε : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (p : 0 < b)
    (outside : ¬ (4*b^2-1/2 ≤ f b ∧ f b ≤ 1/2))
    (N : ℕ) (ep : 0 < ε) :
    ∃ S : Finset Point, N ≤ S.card ∧ |normalized S-b| < ε ∧ (weight S:ℤ) ≠ decode f S := by
  have ex : ∃ y ∈ Set.Icc (-((2*b)^2)) 0, y+f b < -(1/2) ∨ 1/2 < y+f b := by
    by_cases h : 4*b^2-1/2 ≤ f b
    · exact ⟨0,⟨by nlinarith,le_rfl⟩,.inr (by linarith [not_le.mp (fun k => outside ⟨h,k⟩)])⟩
    exact ⟨_,⟨le_rfl,neg_nonpos.mpr (sq_nonneg _)⟩,.inl (by linarith)⟩
  obtain ⟨y,hy,u⟩ := ex
  obtain ⟨P,size,hd,he⟩ := (offset_spectrum (n := id) (show 0 < 2*b by positivity)
    tendsto_id y).mpr hy
  rw [show 2*b/2 = b by ring] at hd
  have l := he.add (hf.continuousAt.tendsto.comp hd)
  have v : ∀ᶠ i in atTop, (weight (P i):ℤ) ≠ decode f (P i) := by
    rcases u with a|a
    · filter_upwards [l.eventually (gt_mem_nhds a)] with i z
      exact fun e => z.not_ge ((decoder _ _).mp e).1
    filter_upwards [l.eventually (lt_mem_nhds a)] with i z
    exact fun e => z.not_ge ((decoder _ _).mp e).2.le
  obtain ⟨i,hi,a,d⟩ := ((eventually_ge_atTop N).and ((Metric.tendsto_nhds.mp hd ε ep).and v)).exists
  rw [Real.dist_eq] at a
  exact ⟨P i,by rw [size];exact hi,a,d⟩

/-- A limit at the boundary must handle a diagonal sequence approaching
from above. Strict failures suffice, so half-integer ties do not matter. -/
theorem right_constraint {f : ℝ → ℝ} (lp : 0 < L) (hf : Continuous f) (h : Adjusted f L) :
    ∃ b : ℝ, L/2 < b ∧ 4*b^2-1/2 ≤ f b ∧ f b ≤ 1/2 := by
  by_contra k
  let u (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have up (i) : 0 < u i := by unfold u; positivity
  have ul : Tendsto u atTop (𝓝 0) := by
    have a : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact a.const_div_atTop _
  choose P a d g using fun i => bad_point hf (by linarith [up i] : 0 < L/2+u i)
    (fun t => k ⟨L/2+u i,by linarith [up i],t⟩) i (up i)
  have hn : Tendsto (fun i => (P i).card) atTop atTop := tendsto_atTop_mono a tendsto_id
  have hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [ul.eventually (gt_mem_nhds (half_pos he))] with i m
    rw [Real.dist_eq,abs_lt]
    have t := abs_lt.mp (d i)
    constructor <;> linarith only [m,t.1,t.2,he]
  obtain ⟨i,j⟩ := (h P hn hd).exists
  exact g i j

theorem reads_iff (lp : 0 < L) (hc : c ≤ 2) :
    Reads c L ↔ (4-c)*(L/2)^2 < 1/2 := by
  refine ⟨fun h => ?_,read_inside lp hc⟩
  obtain ⟨b,p,l,_⟩ := right_constraint (f := fun x => c*x^2) lp (by fun_prop) h
  have t := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ p (by positivity) (by decide : 2 ≠ 0))
    (show 0 < 4-c by linarith)
  linarith only [t,l]

theorem ordinary_readout (lp : 0 < L) : Reads 0 L ↔ L^2 < 1/2 := by
  rw [reads_iff lp (by norm_num),show (4-(0:ℝ))*(L/2)^2 = L^2 by ring]

theorem centered_readout (lp : 0 < L) : Reads 2 L ↔ L < 1 := by
  rw [reads_iff lp (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- Sharp for continuous additive corrections depending only on
D/(n sqrt n). No restriction on arbitrary discrete decoding is implied. -/
theorem continuous_readout (lp : 0 < L) :
    (∃ f : ℝ → ℝ, Continuous f ∧ Adjusted f L) ↔ L < 1 := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨b,p,l,r⟩ := right_constraint lp hf h
    nlinarith
  exact fun h => ⟨fun x => 2*x^2,by fun_prop,(centered_readout lp).mpr h⟩

#print axioms continuous_readout
#print axioms reads_iff
#print axioms ordinary_readout
#print axioms centered_readout

end Spectrum.Band
end Orchard.RealRows.TheoremC
