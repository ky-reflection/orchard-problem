import research.translation.Phase7Complete
import research.translation.CanonicalSemantics

/-!
# Canonical Uniqueness, Bidirectional Edit Distance, and Raw `ℝ × ℝ` Semantics for `Theorem D₀` (Phase 7.2A)

Upgrades the unconditional `23/15` endpoint theorem (`Phase7Endpoint.theorem_D0_explicit`
and `Phase7Complete`) without re-proving Phase 5:
1. Budget-based canonical uniqueness (`canonical_size_of_budget`, `theorem_D0_budget`,
   `theorem_D0_canonical_unique`, `theorem_D0_unique_nearest`) using `CanonicalModel.unique_in_ball`.
2. Bidirectional edit-distance bounds (`theorem_D0_two_sided_edit`) using
   `EditDefect.edit_bound` and `CanonicalSemantics.NearParent.ratio`.
3. Self-contained raw `Finset (ℝ × ℝ)` real-number consumer statements
   (`theorem_D0_raw_real`, `theorem_D0_raw_little_o`, `theorem_D0_raw_fixed_alpha`)
   using `CStatementAudit`, `CSemantics`, and `CanonicalSemantics`.
-/

noncomputable section
open scoped Classical
open Finset Filter Topology

namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)

/-! ### Part 1: Budget-Based Canonical Uniqueness & Nearest Parent -/

/-- Drops `InRange S` from `CanonicalModel.canonical_size`: any point set with
`30000 * budget S ≤ S.card` has room for `CanonicalModel.unique_in_ball` at
radius `1254 * budget S`. -/
theorem canonical_size_of_budget {S : Finset Point}
    (hbud : 30000 * budget S ≤ S.card) :
    10 * (1254 * budget S + 1) + 10 ≤ S.card := by
  have hb : 1 ≤ budget S := le_max_left _ _
  omega

/-- Every point set in the `Theorem D₀` regime satisfies `30000 * budget S ≤ S.card`. -/
theorem theorem_D0_budget {S : Finset Point}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23) :
    30000 * budget S ≤ S.card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbilN, hbilD, _⟩ :=
    Grid.phase7_endpoint_for_scale
      (Grid.three_le_scaleA C₁_D0)
      (Grid.mul_scaleA_le_scaleM C₁_D0 C₂_D0)
      (N_D0_ge.trans hn) hD (rich := 0) (by simp)
  exact size_of_small_ratio (by omega)
    ((Nat.mul_le_mul_right _ (by decide : 60000 ≤ 1000000000)).trans hbilD)

/-- Budget-only analogue of `CanonicalStability.canonical`. -/
theorem canonical_of_budget {S : Finset Point}
    (hbud : 30000 * budget S ≤ S.card) (c : Conclusion S) :
    ∃! H : Finset Homogeneous, NearParent S H := by
  obtain ⟨H, p, e⟩ := c
  exact ⟨H, ⟨p, e⟩, fun _ h => unique_in_ball (canonical_size_of_budget hbud) h.1 p h.2 e⟩

/-- Budget-only analogue of `NearParent.separation`. -/
theorem NearParent.separation_of_budget {S : Finset Point} {H H' : Finset Homogeneous}
    (h : NearParent S H) (hbud : 30000 * budget S ≤ S.card)
    (p : Parent H') (ne : H' ≠ H) :
    S.card < 10 * edits S H' + 20 := by
  by_contra! e
  have hsz := canonical_size_of_budget hbud
  apply ne
  exact unique_in_ball (b := max (1254 * budget S) (edits S H')) (by omega) p h.1
    (le_max_right _ _) (h.2.trans (le_max_left _ _))

/-- Budget-only analogue of `NearParent.nearest`. -/
theorem NearParent.nearest_of_budget {S : Finset Point} {H H' : Finset Homogeneous}
    (h : NearParent S H) (hbud : 30000 * budget S ≤ S.card)
    (p : Parent H') (ne : H' ≠ H) :
    1254 * budget S < edits S H' := by
  have hsep := h.separation_of_budget hbud p ne
  have hsz := canonical_size_of_budget hbud
  omega

/-- Budget-only analogue of `NearParent.distance`. -/
theorem NearParent.distance_of_budget {S : Finset Point} {H : Finset Homogeneous}
    (h : NearParent S H) (hbud : 30000 * budget S ≤ S.card) :
    editDistance S = edits S H := by
  have hm : edits S H ∈ {d : ℕ | ∃ K, Parent K ∧ edits S K = d} := ⟨H, h.1, rfl⟩
  unfold editDistance
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_, hm⟩
  rintro _ ⟨K, p, rfl⟩
  by_cases e : K = H
  · rw [e]
  exact h.2.trans (h.nearest_of_budget hbud p e).le

/-- Budget-only analogue of `NearParent.is_unique_nearest`. -/
theorem NearParent.is_unique_nearest_of_budget {S : Finset Point} {H : Finset Homogeneous}
    (h : NearParent S H) (hbud : 30000 * budget S ≤ S.card) :
    ∃! K : Finset Homogeneous, Parent K ∧ edits S K = editDistance S := by
  refine ⟨H, ⟨h.1, (h.distance_of_budget hbud).symm⟩, ?_⟩
  rintro K ⟨p, e⟩
  exact unique_in_ball (canonical_size_of_budget hbud) p h.1
    (by rw [e, h.distance_of_budget hbud]; exact h.2) h.2

/-- Unique canonical parent in the `1254 * budget S` ball under `Theorem D₀`. -/
theorem theorem_D0_canonical_unique {S : Finset Point}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23) :
    ∃! H : Finset Homogeneous, Parent H ∧ edits S H ≤ 1254 * budget S :=
  canonical_of_budget (theorem_D0_budget hn hD) (theorem_D0_explicit hn hD)

/-- Unique nearest projective parent realizing `editDistance S` under `Theorem D₀`. -/
theorem theorem_D0_unique_nearest {S : Finset Point}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23) :
    (∃! H : Finset Homogeneous, Parent H ∧ edits S H = editDistance S) ∧
    editDistance S ≤ 1254 * budget S := by
  have hbud := theorem_D0_budget hn hD
  obtain ⟨H, hnp, _⟩ := canonical_of_budget hbud (theorem_D0_explicit hn hD)
  exact ⟨hnp.is_unique_nearest_of_budget hbud,
    by rw [hnp.distance_of_budget hbud]; exact hnp.2⟩

/-! ### Part 2: Bidirectional Edit Distance Bounds -/

/-- Two-sided edit distance vs. defect bounds in the `23/15` regime:
upper bound `editDistance S ≤ 1254 * max 1 ⌈D / n⌉₊`, two-sided real ratio
`(1 + D / n) / 2 ≤ 1 + editDistance S ≤ 1255 * (1 + D / n)`, and unconditional
reverse lower bound for every competing `Parent K`. -/
theorem theorem_D0_two_sided_edit {S : Finset Point}
    (hn : N_D0 ≤ S.card) (hD : C_D0 * defects S ^ 15 ≤ S.card ^ 23) :
    editDistance S ≤ 1254 * max 1 ⌈(defects S : ℝ) / S.card⌉₊ ∧
    (1 + (defects S : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
    1 + (editDistance S : ℝ) ≤ 1255 * (1 + (defects S : ℝ) / S.card) ∧
    ∀ K : Finset Homogeneous, Parent K → defects S ≤ S.card + 2 * S.card * edits S K := by
  have hpos : 0 < S.card :=
    Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15) (N_D0_ge.trans hn)
  have hbud := theorem_D0_budget hn hD
  obtain ⟨H, hnp, _⟩ := canonical_of_budget hbud (theorem_D0_explicit hn hD)
  have hdist : editDistance S = edits S H := hnp.distance_of_budget hbud
  have hrat := hnp.ratio hpos
  refine ⟨?_, ?_, ?_, fun K pK => edit_bound S pK⟩
  · rw [hdist, real_ceiling hpos]
    exact hnp.2
  · rw [hdist]
    exact hrat.1
  · rw [hdist]
    exact hrat.2

/-! ### Part 3: Raw `Finset (ℝ × ℝ)` Real-Number Semantics -/

/-- Semantic identification of `editDistance S` in terms of `RealParent` and
the raw symmetric-difference cardinality on lifted affine points. -/
theorem editDistance_eq_raw (S : Finset (ℝ × ℝ)) :
    editDistance S = sInf {d : ℕ | ∃ H : Finset Homogeneous,
      RealParent H ∧ (S.image lift \ H).card + (H \ S.image lift).card = d} := by
  unfold editDistance
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, parent_iff_real, edits_eq]

/-- Explicit raw `Finset (ℝ × ℝ)` package at `N_D0`, `C_D0`: combines
unique canonical `RealParent`, unique nearest `RealParent` realizing
`editDistance S`, upper and two-sided edit-distance bounds, and the
unconditional reverse edit bound for all competing `RealParent K`. -/
theorem theorem_D0_raw_real_explicit {S : Finset (ℝ × ℝ)}
    (hn : N_D0 ≤ S.card)
    (hD : C_D0 * (S.card.choose 2 - 3 * (linesOfSize S 3).card) ^ 15 ≤ S.card ^ 23) :
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    let dist := fun H : Finset Homogeneous =>
      (S.image lift \ H).card + (H \ S.image lift).card
    (∃! H : Finset Homogeneous, RealParent H ∧
      dist H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
    (∃! H : Finset Homogeneous, RealParent H ∧ dist H = editDistance S) ∧
    editDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
    (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
    1 + (editDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) ∧
    ∀ K : Finset Homogeneous, RealParent K → D ≤ S.card + 2 * S.card * dist K := by
  dsimp only
  have hdef : S.card.choose 2 - 3 * (linesOfSize S 3).card = defects S := (raw_defect S).2.1
  rw [hdef] at hD ⊢
  have hpos : 0 < S.card :=
    Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15) (N_D0_ge.trans hn)
  have hcan := theorem_D0_canonical_unique hn hD
  have hnear := theorem_D0_unique_nearest hn hD
  have htwo := theorem_D0_two_sided_edit hn hD
  refine ⟨?_, ?_, htwo.1, htwo.2.1, htwo.2.2.1, ?_⟩
  · simpa only [parent_iff_real, edits_eq, real_ceiling hpos] using hcan
  · simpa only [parent_iff_real, edits_eq] using hnear.1
  · intro K hK
    simpa only [← edits_eq] using htwo.2.2.2 K ((parent_iff_real K).mpr hK)

/-- Existential finite `23/15` endpoint theorem in pure raw `Finset (ℝ × ℝ)`
real-number semantics. -/
theorem theorem_D0_raw_real :
    ∃ C N : ℕ, 0 < C ∧ ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      let dist := fun H : Finset Homogeneous =>
        (S.image lift \ H).card + (H \ S.image lift).card
      C * D ^ 15 ≤ S.card ^ 23 →
      (∃! H : Finset Homogeneous, RealParent H ∧
        dist H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
      (∃! H : Finset Homogeneous, RealParent H ∧ dist H = editDistance S) ∧
      editDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
      (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
      1 + (editDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) ∧
      ∀ K : Finset Homogeneous, RealParent K → D ≤ S.card + 2 * S.card * dist K :=
  ⟨C_D0, N_D0, C_D0_pos, fun _ hn hD => theorem_D0_raw_real_explicit hn hD⟩

/-- Sequence `D = o(n^{23/15})` theorem in pure raw `Finset (ℝ × ℝ)`
real-number semantics (`Filter.Tendsto`). -/
theorem theorem_D0_raw_little_o {P : ℕ → Finset (ℝ × ℝ)}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i =>
        (((P i).card.choose 2 - 3 * (linesOfSize (P i) 3).card : ℕ) : ℝ) /
          ((P i).card : ℝ) ^ ((23 : ℝ) / 15))
      atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let S := P i
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      let dist := fun H : Finset Homogeneous =>
        (S.image lift \ H).card + (H \ S.image lift).card
      (∃! H : Finset Homogeneous, RealParent H ∧
        dist H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
      (∃! H : Finset Homogeneous, RealParent H ∧ dist H = editDistance S) ∧
      editDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
      (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
      1 + (editDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) ∧
      ∀ K : Finset Homogeneous, RealParent K → D ≤ S.card + 2 * S.card * dist K := by
  have hpow : Tendsto (fun i =>
      ((((P i).card.choose 2 - 3 * (linesOfSize (P i) 3).card : ℕ) : ℝ) ^ 15) /
        ((P i).card : ℝ) ^ 23) atTop (𝓝 0) := by
    have h15 := hd.pow 15
    rw [zero_pow (by decide : 15 ≠ 0)] at h15
    refine h15.congr fun i => ?_
    rw [div_pow, ← Real.rpow_natCast (((P i).card : ℝ) ^ ((23 : ℝ) / 15)) 15,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : ((23 : ℝ) / 15) * (15 : ℕ) = (23 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hC_pos : 0 < (C_D0 : ℝ) := by exact_mod_cast C_D0_pos
  filter_upwards [hn.eventually (eventually_ge_atTop N_D0),
    hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (C_D0 : ℝ)))] with i hni hdi
  refine theorem_D0_raw_real_explicit hni ?_
  have hn_pos : 0 < ((P i).card : ℝ) := by
    have h1 : 0 < (P i).card :=
      Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15) (N_D0_ge.trans hni)
    exact_mod_cast h1
  have hmul := (div_lt_div_iff₀ (pow_pos hn_pos 23) hC_pos).mp hdi
  rw [one_mul, mul_comm] at hmul
  exact_mod_cast hmul.le

/-- Fixed-exponent `α < 23 / 15` theorem in pure raw `Finset (ℝ × ℝ)`
real-number semantics for any leading constant `K : ℝ`. -/
theorem theorem_D0_raw_fixed_alpha {α : ℝ} (hα : α < (23 : ℝ) / 15) (K : ℝ) :
    ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
      let dist := fun H : Finset Homogeneous =>
        (S.image lift \ H).card + (H \ S.image lift).card
      (D : ℝ) ≤ K * (S.card : ℝ) ^ α →
      (∃! H : Finset Homogeneous, RealParent H ∧
        dist H ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊) ∧
      (∃! H : Finset Homogeneous, RealParent H ∧ dist H = editDistance S) ∧
      editDistance S ≤ 1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ ∧
      (1 + (D : ℝ) / S.card) / 2 ≤ 1 + (editDistance S : ℝ) ∧
      1 + (editDistance S : ℝ) ≤ 1255 * (1 + (D : ℝ) / S.card) ∧
      ∀ K' : Finset Homogeneous, RealParent K' → D ≤ S.card + 2 * S.card * dist K' := by
  by_cases hK : K ≤ 0
  · refine ⟨N_D0, fun S hS hD => theorem_D0_raw_real_explicit hS ?_⟩
    have h0 : ((S.card.choose 2 - 3 * (linesOfSize S 3).card : ℕ) : ℝ) ≤ 0 :=
      hD.trans (mul_nonpos_of_nonpos_of_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hdef : S.card.choose 2 - 3 * (linesOfSize S 3).card = 0 := by
      exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp [hdef]
  · have hK : 0 < K := lt_of_not_ge hK
    have hδ : (0 : ℝ) < 23 - 15 * α := by linarith
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (23 - 15 * α)) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp (hlim.eventually (eventually_ge_atTop ((C_D0 : ℝ) * K ^ 15)))
    refine ⟨max N_D0 M, fun S hS hD =>
      theorem_D0_raw_real_explicit ((le_max_left _ _).trans hS) ?_⟩
    set D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    have hSM : M ≤ S.card := (le_max_right _ _).trans hS
    have hpow_ge : (C_D0 : ℝ) * K ^ 15 ≤ (S.card : ℝ) ^ (23 - 15 * α) := hM S.card hSM
    have hn_nonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hn_pos : (0 : ℝ) < S.card := by
      have h1 : 0 < S.card :=
        Nat.lt_of_lt_of_le (by positivity : 0 < 300 ^ 15)
          (N_D0_ge.trans ((le_max_left _ _).trans hS))
      exact_mod_cast h1
    have hD15 : (D : ℝ) ^ 15 ≤ K ^ 15 * (S.card : ℝ) ^ (15 * α) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 15
      rw [mul_pow, ← Real.rpow_natCast ((S.card : ℝ) ^ α) 15, ← Real.rpow_mul hn_nonneg] at h1
      have hmul : α * (15 : ℕ) = 15 * α := by push_cast; ring
      rwa [hmul] at h1
    have hreal : (C_D0 : ℝ) * (D : ℝ) ^ 15 ≤ (S.card : ℝ) ^ 23 := by
      have hC0 : (0 : ℝ) ≤ C_D0 := Nat.cast_nonneg _
      have h15a_nonneg : (0 : ℝ) ≤ (S.card : ℝ) ^ (15 * α) := Real.rpow_nonneg hn_nonneg _
      calc
        (C_D0 : ℝ) * (D : ℝ) ^ 15
            ≤ (C_D0 : ℝ) * (K ^ 15 * (S.card : ℝ) ^ (15 * α)) :=
              mul_le_mul_of_nonneg_left hD15 hC0
        _ = ((C_D0 : ℝ) * K ^ 15) * (S.card : ℝ) ^ (15 * α) := by ring
        _ ≤ (S.card : ℝ) ^ (23 - 15 * α) * (S.card : ℝ) ^ (15 * α) :=
              mul_le_mul_of_nonneg_right hpow_ge h15a_nonneg
        _ = (S.card : ℝ) ^ ((23 - 15 * α) + 15 * α) := (Real.rpow_add hn_pos _ _).symm
        _ = (S.card : ℝ) ^ (23 : ℕ) := by
              have hexp : (23 - 15 * α) + 15 * α = (23 : ℕ) := by norm_num
              rw [hexp, Real.rpow_natCast]
    exact_mod_cast hreal

#print axioms canonical_size_of_budget
#print axioms theorem_D0_budget
#print axioms canonical_of_budget
#print axioms theorem_D0_canonical_unique
#print axioms theorem_D0_unique_nearest
#print axioms theorem_D0_two_sided_edit
#print axioms editDistance_eq_raw
#print axioms theorem_D0_raw_real_explicit
#print axioms theorem_D0_raw_real
#print axioms theorem_D0_raw_little_o
#print axioms theorem_D0_raw_fixed_alpha

end Orchard.RealRows.TheoremC
