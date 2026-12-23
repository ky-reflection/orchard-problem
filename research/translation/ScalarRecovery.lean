import research.translation.SparseCriterion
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

theorem Sparse.samples (sp : Sparse B X) :
    ∃ P : ℕ → Finset Point, ∀ᶠ i in atTop,
      Parent (B i) ∧ 3*(B i).card ≤ 4*(P i).card ∧ (P i).card ≤ 2*(B i).card ∧
      edits (P i) (B i) ≤ (X i).card+3 ∧ 24*mass (P i) ≤ (B i).card ∧
      (incidence (B i) (X i) = mass (P i) ∨ (B i).card ≤ 48*mass (P i)) := by
  have e : ∀ i, ∃ S : Finset Point,
      (Parent (B i) ∧ 111000 ≤ (B i).card ∧ 4*(X i).card ≤ (B i).card ∧
        ∀ p ∈ X i, lift p ∉ B i) →
      3*(B i).card ≤ 4*S.card ∧ S.card ≤ 2*(B i).card ∧
      edits S (B i) ≤ (X i).card+3 ∧ 24*mass S ≤ (B i).card ∧
      (incidence (B i) (X i) = mass S ∨ (B i).card ≤ 48*mass S) := by
    intro i
    by_cases a : Parent (B i) ∧ 111000 ≤ (B i).card ∧ 4*(X i).card ≤ (B i).card ∧
        ∀ p ∈ X i, lift p ∉ B i
    · obtain ⟨S,h,k,d,_,m,v⟩ := sample a.1 a.2.1 a.2.2.1 a.2.2.2
      exact ⟨S,fun _ => ⟨h,k,d,m,v⟩⟩
    exact ⟨∅,fun b => (a b).elim⟩
  choose P h using e
  refine ⟨P,?_⟩
  filter_upwards [sp.1.eventually (eventually_ge_atTop 111000),sp.2.1,
    sp.2.2.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i big par sm
  refine ⟨par.1,h i ⟨par.1,big,?_,par.2⟩⟩
  have z : (1:ℝ) ≤ (B i).card := by exact_mod_cast (show 1 ≤ (B i).card by omega)
  have b := (div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < ((B i).card:ℝ)))).mp sm
  have u := Real.sqrt_le_self_iff.mpr (Or.inr z)
  exact_mod_cast (show 4*((X i).card:ℝ) ≤ (B i).card by linarith)

theorem sample_small (sp : Sparse B X) (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (h : ∀ᶠ i in atTop, Parent (B i) ∧ 3*(B i).card ≤ 4*(P i).card ∧
      edits (P i) (B i) ≤ (X i).card+3) :
    Tendsto (fun i => normalized (P i)) atTop (𝓝 0) := by
  have l : Tendsto (fun i => Real.sqrt (B i).card) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp sp.1)
  have u := ((sp.2.2.const_mul 2).add ((tendsto_inv_atTop_zero.comp l).const_mul 7)).const_mul 2
  simp only [Function.comp_def,mul_zero,add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun i => by unfold normalized scale; positivity) ?_
  filter_upwards [h,hn.eventually (eventually_ge_atTop 1),
    sp.1.eventually (eventually_ge_atTop 1)] with i a pos big
  have z : (0:ℝ) < (P i).card := by exact_mod_cast (show 0 < (P i).card from pos)
  have v : (defects (P i):ℝ) ≤ (P i).card + 2*((P i).card:ℝ)*((X i).card+3:ℝ) := by
    exact_mod_cast (edit_bound (P i) a.1).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ a.2.2) _)
  rw [normalized,div_mul_eq_div_div,← mul_div_assoc,← div_eq_mul_inv,← add_div]
  apply compare_div (by positivity) _ (Real.sqrt_pos.mpr (by
    exact_mod_cast (show 0 < (B i).card from big))) (sqrt_half (by have := a.2.1; omega))
  rw [div_le_iff₀ z]
  linarith only [v]

theorem Scalar.local_readout (sc : Scalar)
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 0))
    (cut : ∀ᶠ i in atTop, 18 * mass (P i) ≤ (P i).card) :
    Tendsto (fun i => ratio (P i)) atTop (𝓝 0) := by
  apply (incidence_iff hn hd).mp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have l := incidence_limit hn hd
  rw [tendsto_zero_iff_abs_tendsto_zero] at l
  refine (sc P hn hd).congr' ?_
  filter_upwards [l.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),cut,
    hn.eventually (eventually_ge_atTop 1)] with i a b pos
  have z : (0:ℝ) < (P i).card := by exact_mod_cast (show 0 < (P i).card from pos)
  have u : 0 ≤ ratio (P i) := by unfold ratio; positivity
  have v : ratio (P i) ≤ 1/18 := by
    rw [ratio,div_le_iff₀ z]
    linarith only [show 18*(mass (P i):ℝ) ≤ (P i).card by exact_mod_cast b]
  change |error (P i) - 6*ratio (P i)| < 1/8 at a
  rw [abs_lt] at a
  have e := rounding (S := P i) (by rw [abs_lt]; constructor <;> linarith)
  have eq : round (2*(defects (P i):ℝ)/(P i).card) = (weight (P i):ℤ)+2 := by omega
  simp only [Function.comp_apply,distanceZ,eq,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,error]

theorem Scalar.sparse (sc : Scalar) : SparseSum := by
  intro B X sp
  obtain ⟨P,h⟩ := sp.samples
  have hn := large_half (n := fun i => (P i).card) sp.1 (h.mono fun i a => by have := a.2.1; omega)
  have hd := sample_small sp hn (h.mono fun i a => ⟨a.1,a.2.1,a.2.2.2.1⟩)
  have l := sc.local_readout hn hd (by
    filter_upwards [h] with i a
    have := a.2.1
    have := a.2.2.2.2.1
    omega)
  have u := l.const_mul 2
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [h,l.eventually (gt_mem_nhds (show (0:ℝ) < 1/96 by norm_num)),
    hn.eventually (eventually_ge_atTop 1)] with i a r pos
  have z : (0:ℝ) < (P i).card := by exact_mod_cast (show 0 < (P i).card from pos)
  have ne : ¬ (B i).card ≤ 48*mass (P i) := by
    rw [ratio,div_lt_iff₀ z] at r
    intro b
    have t : (P i).card ≤ 96*mass (P i) := by have := a.2.2.1; omega
    linarith only [r,show ((P i).card:ℝ) ≤ 96*(mass (P i):ℝ) by exact_mod_cast t]
  rw [a.2.2.2.2.2.resolve_right ne]
  exact compare_div (Nat.cast_nonneg _) le_rfl z (by exact_mod_cast a.2.2.1)

theorem scalar_iff_weighted : Scalar ↔ Weighted := ⟨fun h => h.sparse.weighted,Weighted.scalar⟩
theorem weighted_iff_sparse : Weighted ↔ SparseSum := ⟨fun h => h.scalar.sparse,SparseSum.weighted⟩
#print axioms scalar_iff_weighted
#print axioms weighted_iff_sparse

end Spectrum
end Orchard.RealRows.TheoremC
