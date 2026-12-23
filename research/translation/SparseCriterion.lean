import research.translation.SparseSample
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

def Sparse (B : ℕ → Finset Homogeneous) (X : ℕ → Finset Point) : Prop :=
  Tendsto (fun i => (B i).card) atTop atTop ∧
  (∀ᶠ i in atTop, Parent (B i) ∧ ∀ p ∈ X i, lift p ∉ B i) ∧
  Tendsto (fun i => ((X i).card:ℝ)/Real.sqrt (B i).card) atTop (𝓝 0)

def SparseSum : Prop := ∀ B X, Sparse B X →
  Tendsto (fun i => (incidence (B i) (X i):ℝ)/(B i).card) atTop (𝓝 0)

def Weighted : Prop := ∀ P : ℕ → Finset Point,
  Tendsto (fun i => (P i).card) atTop atTop →
  Tendsto (fun i => normalized (P i)) atTop (𝓝 0) →
  Tendsto (fun i => error (P i)) atTop (𝓝 0)

def distanceZ (x : ℝ) := |x - round x|

theorem distanceZ_min (x : ℝ) (z : ℤ) : distanceZ x ≤ |x - z| := round_le x z

def Scalar : Prop := ∀ P : ℕ → Finset Point,
  Tendsto (fun i => (P i).card) atTop atTop →
  Tendsto (fun i => normalized (P i)) atTop (𝓝 0) →
  Tendsto (fun i => distanceZ (2*(defects (P i):ℝ)/(P i).card)) atTop (𝓝 0)

theorem Weighted.scalar (w : Weighted) : Scalar := by
  intro P hn hd
  have h := w P hn hd
  rw [tendsto_zero_iff_abs_tendsto_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => abs_nonneg _) (Eventually.of_forall fun i => ?_)
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_ofNat,error,Function.comp_apply] using
    distanceZ_min (2*(defects (P i):ℝ)/(P i).card) (weight (P i)+2)

theorem large_half {m n : ℕ → ℕ} (h : Tendsto m atTop atTop)
    (e : ∀ᶠ i in atTop, m i ≤ 2*n i) : Tendsto n atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (2*b)),e] with i a b
  omega

theorem compare_div {u v a b : ℝ} (hu : 0 ≤ u) (h : u ≤ v)
    (ha : 0 < a) (hb : a ≤ 2*b) : u/b ≤ 2*(v/a) := by
  have z : 0 < b := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ z ha]
  nlinarith only [mul_le_mul_of_nonneg_right h ha.le,mul_le_mul_of_nonneg_left hb (hu.trans h)]

theorem sqrt_half {m n : ℕ} (h : m ≤ 2*n) :
    Real.sqrt m ≤ 2*Real.sqrt n := by
  rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  exact_mod_cast (show m ≤ 2^2*n by omega)

theorem canonical_sparse (sizes : Tendsto (fun i => (P i).card) atTop atTop)
    (small : Tendsto (fun i => normalized (P i)) atTop (𝓝 0)) :
    Sparse (fun i => model (P i)) (fun i => external (P i) (model (P i))) ∧
    ∀ᶠ i in atTop, (model (P i)).card ≤ 2*(P i).card := by
  obtain ⟨N,h⟩ := model_control
  have ev : ∀ᶠ i in atTop, 0 < (P i).card ∧ decodes (P i) (model (P i)) ∧
      weight (P i) = cost (P i) (model (P i)) ∧
      (P i).card ≤ 2*(model (P i)).card ∧ (model (P i)).card ≤ 2*(P i).card := by
    filter_upwards [sizes.eventually (eventually_ge_atTop N),
      small.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a b
    obtain ⟨n,d,e,_⟩ := h _ a (le_of_lt b)
    refine ⟨n,d,e,?_⟩
    have u := counts (P i) (model (P i))
    have v := d.2
    rw [edits_eq] at v
    unfold holes outside at u
    omega
  refine ⟨⟨large_half sizes (ev.mono fun i a => a.2.2.2.1),
    ev.mono fun i a => ⟨a.2.1.1,fun _ hp => ext_not hp⟩,?_⟩,ev.mono fun i a => a.2.2.2.2⟩
  have l := (relative_limit sizes small).const_mul 2
  rw [mul_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [ev] with i a
  apply compare_div (by positivity) _ (scale_pos a.1) (sqrt_half a.2.2.2.1)
  rw [ext_card,a.2.2.1,cost]
  exact_mod_cast (show outside (P i) (model (P i)) ≤ holes (P i) (model (P i)) +
    2*outside (P i) (model (P i))+1 by omega)

theorem SparseSum.weighted (s : SparseSum) : Weighted := by
  intro P hn hd
  obtain ⟨sp,h⟩ := canonical_sparse hn hd
  apply (incidence_iff hn hd).mpr
  have l := (s _ _ sp).const_mul 2
  rw [mul_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun i => by unfold ratio; positivity) ?_
  filter_upwards [sp.1.eventually (eventually_ge_atTop 1),h] with i a b
  exact compare_div (Nat.cast_nonneg _) le_rfl (by exact_mod_cast (show 0 < (model (P i)).card from a))
    (by exact_mod_cast b)

end Spectrum
end Orchard.RealRows.TheoremC
