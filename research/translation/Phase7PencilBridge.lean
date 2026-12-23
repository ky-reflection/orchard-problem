import research.translation.Phase7Filter
import research.translation.Phase7FilteredOverlap
import research.translation.TriangleLoss
import research.translation.Phase7Dominant
import research.translation.Phase7Budgets
import research.translation.Phase7Recovery
import research.translation.PPole
import research.translation.PCharge

/-!
# Phase 7.1B Pencil Bridge & Endpoint Conditional Recovery

Integrates the Phase 7.1B components:
- Good-point filtering (`Phase7Filter`),
- Filtered pencil overlap & separation (`Phase7FilteredOverlap`),
- Non-concurrent weighted-triangle loss & concurrent pruning (`TriangleLoss`),
- Dominant pencil extraction & additive vertical bridge (`Phase7Dominant`),
- Finite polynomial parameter budgets (`Phase7Budgets`),
- Cubic recovery from small defect ratio (`Phase7Recovery`).

Establishes:
1. `goodCoordinated_to_coordinatedAt`
2. `phase7_goodCoordinated_obstruction`
3. `phase7_goodClean_obstruction`
4. `phase7_endpoint_pencil_closure`
5. `phase7_endpoint_conditional_recovery`
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Projection from `GoodCoordinated S t Δ` to `Pencil.CoordinatedAt S (t + 3)`. -/
theorem goodCoordinated_to_coordinatedAt {S : Finset Point} {t Δ : ℕ} {x y z : Point}
    (h : GoodCoordinated S t Δ x y z) : Pencil.CoordinatedAt S (t + 3) x y z := by
  obtain ⟨_, _, _, w, v, k, lw, lv, lk, _, _, _, rest⟩ := h
  exact ⟨w, v, k, lw, lv, lk, rest⟩

/-- Parametric finite obstruction for any `GoodCoordinated` linear triple system:
prunes non-concurrent triples (`N_nc`) and rare pencils (`N_rare`), verifies
zero pairwise excess on heavy filtered active sets, and triggers
`dominant_pencil_contradiction`. -/
theorem phase7_goodCoordinated_obstruction {S : Finset Point} {t L Δ J : ℕ} {T : Triples}
    (ht : 3 ≤ t) (hn : 200 ≤ S.card)
    (hJ : 4 ≤ J) (hJD : 4 * defects S ≤ J ^ 2)
    (hJL : 6 * S.card * J ≤ L ^ 2)
    (hov : (6 * S.card) ^ 6 * 9830400 * (Δ + 1) ≤ t ^ 6 * L ^ 4)
    (hT : linearTriple S T)
    (hco : ∀ x y z, T x y z → GoodCoordinated S t Δ x y z) :
    ∃ N_nc N_rare : ℕ,
      t ^ 2 * N_nc ^ 2 ≤ 1000 * defects S ^ 3 ∧
      t * N_rare ≤ 16 * L * defects S ∧
      S.card ^ 2 < 50000 * (4 * (uncovered S T + N_nc + N_rare) + 3 * S.card) := by
  obtain ⟨M, hm⟩ := Pencil.all_joints S
  let dummy : Rechart := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, by simp [Homogeneous.det]⟩
  let _ : Nonempty Rechart := ⟨dummy⟩
  choose! G hG using fun O (hO : O ∈ M) => Pencil.chart S (hm.1 O hO)
  obtain ⟨hT1_lin, hT1_unc, hnc_bound, _⟩ :=
    Pencil.concurrent_pruning_at hm hG ht hT
      (fun x y z h => goodCoordinated_to_coordinatedAt (hco x y z h))
  let T₁ : Triples := Pencil.ConcTriples S M T
  let N_nc : ℕ := Grid.mass S S (Pencil.NonConcPair S M T)
  let F : Homogeneous → Finset Point := fun O => Pencil.goodActive S t Δ (G O)
  let H : Finset Homogeneous := M.filter fun O => L ≤ (F O).card
  let P_H : Triples := fun x y z => ∃ O ∈ H, Pencil.ConcurrentAt S x y z O
  let T₂ : Triples := pruneTriple T₁ P_H
  let N_rare : ℕ := Grid.mass S S (fun x y => ∃ z ∈ S, T₁ x y z ∧ ¬ P_H x y z)
  have hP_sym : ∀ x y z, P_H x y z → P_H y x z ∧ P_H x z y := by
    rintro x y z ⟨O, hO, hc⟩
    exact ⟨⟨O, hO, hc.swap_xy⟩, ⟨O, hO, hc.swap_yz⟩⟩
  have hT2_lin : linearTriple S T₂ := pruneTriple_linear hT1_lin hP_sym
  have hT2_unc : uncovered S T₂ ≤ uncovered S T₁ + N_rare := pruneTriple_uncovered S T₁ P_H
  -- Bound rare-pencil pruning loss via `goodActive_sum_bound`.
  have hrare_bound : t * N_rare ≤ 16 * L * defects S := by
    let R : Finset Homogeneous := M.filter fun O => (F O).card < L
    have hcard_eq :
        N_rare = ((S ×ˢ S).filter fun p => ∃ z ∈ S, T₁ p.1 p.2 z ∧ ¬ P_H p.1 p.2 z).card := by
      simp only [N_rare, card_filter, sum_product, Grid.mass]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : ∃ z ∈ S, T₁ x y z ∧ ¬ P_H x y z
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have hsub :
        ((S ×ˢ S).filter fun p => ∃ z ∈ S, T₁ p.1 p.2 z ∧ ¬ P_H p.1 p.2 z) ⊆
          R.biUnion fun O => F O ×ˢ F O := by
      intro p hp
      obtain ⟨_, z, _, ⟨hTxyz, O, hOM, hconcO⟩, hnotH⟩ := mem_filter.mp hp
      have hlt : (F O).card < L := by
        by_contra hge
        exact hnotH ⟨O, mem_filter.mpr ⟨hOM, Nat.le_of_not_lt hge⟩, hconcO⟩
      obtain ⟨A, B, C, hfr, _, ha, hb, hc⟩ := hconcO
      obtain ⟨_, hxp, hyp, _⟩ :=
        goodCoordinated_of_concurrent (hco p.1 p.2 z hTxyz) (hm.1 O hOM) (hG O hOM)
          ⟨A, B, C, hfr, ha, hb, hc⟩
      exact mem_biUnion.mpr ⟨O, mem_filter.mpr ⟨hOM, hlt⟩, mem_product.mpr ⟨hxp, hyp⟩⟩
    have hNrare_le : N_rare ≤ L * ∑ O ∈ M, (F O).card := by
      calc
        N_rare = ((S ×ˢ S).filter fun p => ∃ z ∈ S, T₁ p.1 p.2 z ∧ ¬ P_H p.1 p.2 z).card :=
          hcard_eq
        _ ≤ (R.biUnion fun O => F O ×ˢ F O).card := card_le_card hsub
        _ ≤ ∑ O ∈ R, (F O ×ˢ F O).card := card_biUnion_le
        _ = ∑ O ∈ R, (F O).card * (F O).card :=
          sum_congr rfl fun O _ => card_product (F O) (F O)
        _ ≤ ∑ O ∈ R, L * (F O).card :=
          sum_le_sum fun O hO => Nat.mul_le_mul_right _ (Nat.le_of_lt (mem_filter.mp hO).2)
        _ = L * ∑ O ∈ R, (F O).card := by rw [mul_sum]
        _ ≤ L * ∑ O ∈ M, (F O).card :=
          Nat.mul_le_mul_left L (sum_le_sum_of_subset (filter_subset _ M))
    have hsum := Pencil.goodActive_sum_bound (t := t) (Δ := Δ) M G
      (fun O hO => ⟨hm.1 O hO, hG O hO⟩)
    calc
      t * N_rare ≤ t * (L * ∑ O ∈ M, (F O).card) := Nat.mul_le_mul_left t hNrare_le
      _ = L * (t * ∑ O ∈ M, (F O).card) := by ring
      _ ≤ L * (16 * defects S) := Nat.mul_le_mul_left L hsum
      _ = 16 * L * defects S := by ring
  -- Zero pairwise excess on heavy filtered active sets `H`.
  have hexcess : Grid.totalExcess H S F 3 = 0 := by
    refine Grid.no_excess H S F 3 fun O hO P hP hne => ?_
    obtain ⟨hOM, hLO⟩ := mem_filter.mp hO
    obtain ⟨hPM, hLP⟩ := mem_filter.mp hP
    have hL2 : L ^ 2 ≤ (F O).card * (F P).card := by
      rw [sq]
      exact Nat.mul_le_mul hLO hLP
    have h1 : 6 * S.card * J ≤ (F O).card * (F P).card := hJL.trans hL2
    have hL4 : L ^ 4 ≤ ((F O).card * (F P).card) ^ 2 := by
      have hsq := Nat.pow_le_pow_left hL2 2
      rwa [← pow_mul] at hsq
    have h2 : (6 * S.card) ^ 6 * 9830400 * (Δ + 1) ≤ ((F O).card * (F P).card) ^ 2 * t ^ 6 := by
      calc
        (6 * S.card) ^ 6 * 9830400 * (Δ + 1)
            ≤ t ^ 6 * L ^ 4 := hov
        _ ≤ t ^ 6 * ((F O).card * (F P).card) ^ 2 := Nat.mul_le_mul_left _ hL4
        _ = ((F O).card * (F P).card) ^ 2 * t ^ 6 := by ring
    convert Pencil.goodActive_sep (by omega : 0 < t) (hm.1 O hOM) (hm.1 P hPM) hne
      (hG O hOM) (hG P hPM) hJ hJD h1 h2
  -- Cover every triple of `T₂` by `SymLive` + `goodActive` in `H`.
  have hcov : ∀ x y z, T₂ x y z →
      ∃ O ∈ H, Pencil.SymLive S t (G O) x y z ∧ x ∈ F O ∧ y ∈ F O ∧ z ∈ F O := by
    rintro x y z ⟨⟨hTxyz, _⟩, O, hOH, hconcO⟩
    have hOM : O ∈ M := (mem_filter.mp hOH).1
    obtain ⟨A, B, C, hfr, _, ha, hb, hc⟩ := hconcO
    exact ⟨O, hOH, goodCoordinated_of_concurrent (hco x y z hTxyz) (hm.1 O hOM) (hG O hOM)
      ⟨A, B, C, hfr, ha, hb, hc⟩⟩
  have hcontra := Pencil.dominant_pencil_contradiction hn H G F
    (fun O _ => Pencil.goodActive_subset S t Δ (G O)) hT2_lin hcov
  rw [hexcess, mul_zero, add_zero] at hcontra
  have hunc_tot : uncovered S T₂ ≤ uncovered S T + N_nc + N_rare :=
    hT2_unc.trans (Nat.add_le_add_right hT1_unc N_rare)
  refine ⟨N_nc, N_rare, hnc_bound, hrare_bound, ?_⟩
  exact hcontra.trans_le (Nat.mul_le_mul_left 50000
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hunc_tot) _))

/-- Parametric obstruction instantiated on `GoodClean S t Δ B` with `Input S c`
and `ShortSupportsAt S B`. -/
theorem phase7_goodClean_obstruction {S : Finset Point} {t L Δ J B : ℕ}
    {c : ArrangementRuns S}
    (ht : 3 ≤ t) (hn : 200 ≤ S.card)
    (hJ : 4 ≤ J) (hJD : 4 * defects S ≤ J ^ 2)
    (hJL : 6 * S.card * J ≤ L ^ 2)
    (hov : (6 * S.card) ^ 6 * 9830400 * (Δ + 1) ≤ t ^ 6 * L ^ 4)
    (hc : Input S c) (hs : ShortSupportsAt S B) :
    ∃ u N_nc N_rare : ℕ,
      (Δ + 1) * u ≤ 540 * t * (Δ + 1) * defects S + 108 * S.card * defects S +
        6 * (Δ + 1) * Grid.mass S S (RichPairAt S (t + 3) B) ∧
      t ^ 2 * N_nc ^ 2 ≤ 1000 * defects S ^ 3 ∧
      t * N_rare ≤ 16 * L * defects S ∧
      S.card ^ 2 < 50000 * (4 * (u + N_nc + N_rare) + 3 * S.card) := by
  obtain ⟨N_nc, N_rare, hnc, hrare, hgap⟩ :=
    phase7_goodCoordinated_obstruction (T := GoodClean S t Δ B)
      ht hn hJ hJD hJL hov (goodClean_linear S t Δ B)
      (fun _ _ _ h => goodCoordinate hc hs h)
  exact ⟨uncovered S (GoodClean S t Δ B), N_nc, N_rare,
    goodClean_loss (Δ := Δ) (B := B) hc (by omega), hnc, hrare, hgap⟩

/-- Concrete `23/15` endpoint pencil closure: at scale `N_actual ≤ S.card` and
`C_eps_actual * defects S ^ 15 ≤ S.card ^ 23`, there exists a window length
`t ≥ 3` ruling out small `RichPairAt S (t + 3) B` mass under `ShortSupportsAt S B`. -/
theorem phase7_endpoint_pencil_closure {S : Finset Point}
    (hn : Grid.N_actual ≤ S.card)
    (hD : Grid.C_eps_actual * defects S ^ 15 ≤ S.card ^ 23) :
    ∃ t : ℕ, 3 ≤ t ∧ S.card ^ 7 ≤ t ^ 15 ∧ t ^ 15 ≤ 3 ^ 15 * S.card ^ 7 ∧
      ∀ (c : ArrangementRuns S) (B : ℕ), Input S c → ShortSupportsAt S B →
        6000000 * Grid.mass S S (RichPairAt S (t + 3) B) ≤ S.card ^ 2 → False := by
  let rich : ℕ := S.card ^ 2 / 6000000
  have hrich : 6000000 * rich ≤ S.card ^ 2 := Nat.mul_div_le (S.card ^ 2) 6000000
  obtain ⟨t, L, Δ, J, ht, ht_lo, ht_hi, hJ, hJD, hJL, hov, _, hn60k, hbudget⟩ :=
    Grid.phase7_endpoint_actual hn hD hrich
  refine ⟨t, ht, ht_lo, ht_hi, fun c B hc hs hmass => ?_⟩
  have hmass_le : Grid.mass S S (RichPairAt S (t + 3) B) ≤ rich := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 6000000)).mpr ?_
    rwa [Nat.mul_comm]
  obtain ⟨u, N_nc, N_rare, hu, hnc, hrare, hgap⟩ :=
    phase7_goodClean_obstruction ht (by omega : 200 ≤ S.card) hJ hJD hJL hov hc hs
  have hu' : (Δ + 1) * u ≤ 540 * t * (Δ + 1) * defects S + 108 * S.card * defects S +
      6 * (Δ + 1) * rich :=
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (6 * (Δ + 1)) hmass_le) _)
  have hle := hbudget u N_nc N_rare hu' hnc hrare
  omega

/-- End-to-end conditional cubic recovery at the `23/15` endpoint:
assuming `SmallConics S` and the `RichPairAt` mass bound at the chosen window
scale `t + 3`, the full Orchard `Conclusion S` follows. -/
theorem phase7_endpoint_conditional_recovery {S : Finset Point}
    (hn : Grid.N_actual ≤ S.card)
    (hD : Grid.C_eps_actual * defects S ^ 15 ≤ S.card ^ 23) :
    ∃ t : ℕ, 3 ≤ t ∧ S.card ^ 7 ≤ t ^ 15 ∧ t ^ 15 ≤ 3 ^ 15 * S.card ^ 7 ∧
      (SmallConics S →
       6000000 * Grid.mass S S (RichPairAt S (t + 3) (203 * budget S)) ≤ S.card ^ 2 →
       Conclusion S) := by
  obtain ⟨t, ht, ht_lo, ht_hi, hclose⟩ := phase7_endpoint_pencil_closure hn hD
  refine ⟨t, ht, ht_lo, ht_hi, fun hq hmass => ?_⟩
  have hn30k : 30000 ≤ S.card := (by norm_num : 30000 ≤ Grid.N_actual).trans hn
  have h60k : 60000 * defects S ≤ S.card ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 15 ≠ 0)).mp
    have hc : 60000 ^ 15 ≤ Grid.C_eps_actual := by
      have h1 : 60000 ^ 15 ≤ 1200000000 ^ 15 :=
        Nat.pow_le_pow_left (by decide : 60000 ≤ 1200000000) 15
      exact h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
    calc
      (60000 * defects S) ^ 15
          = 60000 ^ 15 * defects S ^ 15 := by ring
      _ ≤ Grid.C_eps_actual * defects S ^ 15 := Nat.mul_le_mul_right _ hc
      _ ≤ S.card ^ 23 := hD
      _ ≤ S.card ^ 30 := Nat.pow_le_pow_right (by omega : 0 < S.card) (by decide : 23 ≤ 30)
      _ = (S.card ^ 2) ^ 15 := by ring
  have hbud : 30000 * budget S ≤ S.card := size_of_small_ratio hn30k h60k
  have hb : 1 ≤ budget S := le_max_left _ _
  have hd : defects S ≤ budget S * S.card := (ceiling (by omega : 0 < S.card) hb).mp le_rfl
  obtain ⟨c, hc⟩ := input hb hd hbud
  by_cases hL : Large S
  · exact recover hc hbud hL
  · exact (hclose c (203 * budget S) hc (small hc (by omega) hL hq).at hmass).elim

#print axioms goodCoordinated_to_coordinatedAt
#print axioms phase7_goodCoordinated_obstruction
#print axioms phase7_goodClean_obstruction
#print axioms phase7_endpoint_pencil_closure
#print axioms phase7_endpoint_conditional_recovery

end Orchard.RealRows.TheoremC
