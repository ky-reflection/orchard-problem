import research.translation.BandInverse
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {P : ℕ → Finset Point} {L x : ℝ} {n w : ℕ → ℕ}

theorem error_eq (S : Finset Point) (h : 0 < weight S) :
    error S = -(value S.card (weight S) S*((weight S:ℝ)/scale S)^2) := by
  have z : (weight S:ℝ) ≠ 0 := by positivity
  unfold error value shift scale
  rw [div_pow,Real.sq_sqrt (by positivity),div_mul_div_comm]
  by_cases b : S.card = 0
  · -- The open decoding ball is empty for zero observations.
    unfold weight at h
    split at h
    · rename_i d
      have := (Classical.choose_spec d).1.2
      omega
    omega
  have p : (S.card:ℝ) ≠ 0 := by exact_mod_cast b
  field_simp
  ring

/-- Every critical sequence stays inside the asymptotic interval,
even if its offset has no limit. -/
theorem bounds_of_weight (lp : 0 < L) (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hw : Tendsto (fun i => (weight (P i):ℝ)/scale (P i)) atTop (𝓝 L)) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ i in atTop, -(L^2)-ε < error (P i) ∧ error (P i) < ε := by
  have g := regime (w := fun i => weight (P i)) lp hn hw
  let δ := ε/(2*L^2)
  have dp : 0 < δ := by unfold δ; positivity
  have t : δ*L^2 = ε/2 := by unfold δ; field_simp
  have a := ((hw.pow 2).const_mul δ).eventually (gt_mem_nhds (show δ*L^2 < ε by linarith))
  have b := ((hw.pow 2).const_mul (1+δ)).eventually
    (gt_mem_nhds (show (1+δ)*L^2 < L^2+ε by linarith))
  filter_upwards [a,b,g.large,g.same,g.upper dp] with i s u r e f
  rw [e] at f
  have j := f _ ⟨P i,rfl,rfl,rfl⟩
  have k := mul_le_mul_of_nonneg_right j.1.le (sq_nonneg ((weight (P i):ℝ)/scale (P i)))
  have l := mul_le_mul_of_nonneg_right j.2.le (sq_nonneg ((weight (P i):ℝ)/scale (P i)))
  rw [error_eq _ r.1]
  constructor <;> linarith only [s,u,k,l]

theorem bounds (lp : 0 < L) (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2))) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ i in atTop, -(L^2)-ε < error (P i) ∧ error (P i) < ε := by
  have hw := weight_limit hn hd
  rw [show 2*(L/2) = L by ring] at hw
  exact bounds_of_weight lp hn hw h

theorem limit_mem (lp : 0 < L) (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)))
    (he : Tendsto (fun i => error (P i)) atTop (𝓝 x)) :
    x ∈ Set.Icc (-(L^2)) 0 := by
  constructor
  · by_contra! v
    let a := (-(L^2)-x)/2
    have j := bounds lp hn hd (show 0 < a by unfold a; linarith)
    obtain ⟨i,b,h⟩ := (j.and (he.eventually_le_const (show x < x+a by unfold a; linarith))).exists
    unfold a at *
    linarith [b.1]
  by_contra! v
  obtain ⟨i,b,h⟩ := ((bounds lp hn hd (half_pos v)).and
    (he.eventually_const_le (half_lt_self v))).exists
  exact b.2.not_ge h

theorem attained (lp : 0 < L) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun i => (w i:ℝ)/Real.sqrt (n i)) atTop (𝓝 L))
    (hx : x ∈ Set.Icc (-(L^2)) 0) :
    ∃ P : ℕ → Finset Point, (∀ i, (P i).card = n i) ∧
      (∀ᶠ i in atTop, weight (P i) = w i) ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => error (P i)) atTop (𝓝 x) := by
  let z := -x/L^2
  have zp : z ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (neg_nonneg.mpr hx.2) (sq_nonneg _),?_⟩
    exact (div_le_one (by positivity : 0 < L^2)).mpr (by linarith [hx.1])
  obtain ⟨A,a,b⟩ := track lp hn hw (fun _ => z) (fun _ => zp)
  let P (i : ℕ) := if (A i).card = n i then A i else
    (Finset.range (n i)).image fun j : ℕ => ((j:ℝ),(0:ℝ))
  have all (i) : (P i).card = n i := by
    unfold P
    split
    · assumption
    rw [card_image_of_injective,card_range]
    intro u v e
    exact_mod_cast (show (u:ℝ) = (v:ℝ) from congrArg Prod.fst e)
  have valid : ∀ᶠ i in atTop, P i = A i ∧ weight (P i) = w i := by
    filter_upwards [a] with i v
    simp only [P,ite_eq_left v.1,v.2,and_self]
  have v := b.add_const z
  simp only [sub_add_cancel,zero_add] at v
  have j := (v.mul (hw.pow 2)).neg
  rw [show -(z*L^2) = x by unfold z; field_simp] at j
  have er : Tendsto (fun i => error (P i)) atTop (𝓝 x) := by
    apply j.congr'
    filter_upwards [valid,(regime lp hn hw).large] with i t u
    have p : 0 < weight (P i) := t.2.symm ▸ u.1
    rw [error_eq _ p,scale,all,t.2,t.1]
  refine ⟨P,all,valid.mono (fun i t => t.2),?_,er⟩
  have s : Tendsto (fun i => Real.sqrt (n i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have m := (((er.div_atTop s).add hw).add (s.const_div_atTop 2)).div_const 2
  rw [zero_add,add_zero] at m
  apply m.congr'
  filter_upwards [valid] with i t
  unfold normalized scale error
  rw [all,t.2,div_mul_eq_div_div]
  ring

end Spectrum.Band
end Orchard.RealRows.TheoremC
