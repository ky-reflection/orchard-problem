import research.translation.Phase7Budgets
import research.translation.Phase7Recovery

/-!
# Parametric `23/15` Scale & Tail-to-Rich-Mass Closure (Phase 7.2A)

Generalizes `Orchard.Grid.phase7_endpoint_actual` to arbitrary window scale
factor `A ≥ 3` (`t = A * s ^ 7`, `M ≥ 1200000000 * A`), provides non-circular
pure-`ℕ` parameter constructors `(C₁, C₂) ↦ (scaleA, scaleK, scaleM, scaleC, scaleN)`,
and bridges the dyadic 9-DOF tail bound directly to `6000000 * mass ≤ S.card ^ 2`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Grid

/-- Pure-`ℕ` rounding bound `n ^ 7 ≤ 2 * s ^ 105` from `300 ≤ s` and `n ≤ (s + 1) ^ 15`. -/
theorem scale15_pow_seven {n s : ℕ} (hs : 300 ≤ s) (hhi : n ≤ (s + 1) ^ 15) :
    n ^ 7 ≤ 2 * s ^ 105 := by
  have h10n : 10 * n ≤ 11 * s ^ 15 := (scale15_rounding hs hhi).1
  have hpow := Nat.pow_le_pow_left h10n 7
  have hnum : 11 ^ 7 ≤ 2 * 10 ^ 7 := by norm_num
  have hmul : 10 ^ 7 * n ^ 7 ≤ 10 ^ 7 * (2 * s ^ 105) := by
    calc
      10 ^ 7 * n ^ 7 = (10 * n) ^ 7 := by ring
      _ ≤ (11 * s ^ 15) ^ 7 := hpow
      _ = 11 ^ 7 * s ^ 105 := by ring
      _ ≤ (2 * 10 ^ 7) * s ^ 105 := Nat.mul_le_mul_right _ hnum
      _ = 10 ^ 7 * (2 * s ^ 105) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Parametric `23/15` endpoint budget theorem for arbitrary fixed window scale `A ≥ 3`
and defect scale `M ≥ 1200000000 * A`, with `t = A * s ^ 7`, `L = 225 * s ^ 14`,
`Δ = s ^ 8`, `J = s ^ 12` at `s = ⌊n^{1/15}⌋`. -/
theorem phase7_endpoint_for_scale {A M n D rich : ℕ}
    (hA : 3 ≤ A) (hM : 1200000000 * A ≤ M)
    (hn : 300 ^ 15 ≤ n) (hD : 10 * M ^ 15 * D ^ 15 ≤ n ^ 23)
    (hrich : 6000000 * rich ≤ n ^ 2) :
    ∃ s t L Δ J : ℕ,
      300 ≤ s ∧ s ^ 15 ≤ n ∧ n ≤ (s + 1) ^ 15 ∧
      t = A * s ^ 7 ∧ L = 225 * s ^ 14 ∧ Δ = s ^ 8 ∧ J = s ^ 12 ∧
      3 ≤ t ∧ n ^ 7 ≤ t ^ 15 ∧ t ^ 15 ≤ A ^ 15 * n ^ 7 ∧
      4 ≤ J ∧ 4 * D ≤ J ^ 2 ∧
      6 * n * J ≤ L ^ 2 ∧
      (6 * n) ^ 6 * 9830400 * (Δ + 1) ≤ t ^ 6 * L ^ 4 ∧
      10 * n ≤ 11 * s ^ 15 ∧ M * D ≤ s ^ 23 ∧
      1000000000 ≤ n ∧ 1000000000 * D ≤ n ^ 2 ∧
      ∀ u N_nc N_rare : ℕ,
        (Δ + 1) * u ≤ 540 * t * (Δ + 1) * D + 108 * n * D + 6 * (Δ + 1) * rich →
        t ^ 2 * N_nc ^ 2 ≤ 1000 * D ^ 3 →
        t * N_rare ≤ 16 * L * D →
        50000 * (4 * (u + N_nc + N_rare) + 3 * n) ≤ n ^ 2 := by
  obtain ⟨s, hs, hlo, hhi⟩ := exists_scale15 hn
  set t := A * s ^ 7
  set L := 225 * s ^ 14
  set Δ := s ^ 8
  set J := s ^ 12
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le (by decide : 0 < 300) hs
  have hs7_pos : 0 < s ^ 7 := pow_pos hs_pos 7
  have hA_pos : 0 < A := Nat.lt_of_lt_of_le (by decide : 0 < 3) hA
  have ht_pos : 0 < t := Nat.mul_pos hA_pos hs7_pos
  have hM_ge_36 : 3600000000 ≤ M := by
    calc
      3600000000 = 1200000000 * 3 := by norm_num
      _ ≤ 1200000000 * A := Nat.mul_le_mul_left _ hA
      _ ≤ M := hM
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 3600000000) hM_ge_36
  obtain ⟨h10n, hn6, _⟩ := scale15_rounding hs hhi
  have hMD : M * D ≤ s ^ 23 := defect_scale15 hs hhi hD
  have hs15_ge : 300 ^ 15 ≤ s ^ 15 := Nat.pow_le_pow_left hs 15
  have hn_ge_1125000 : 1125000 ≤ n :=
    (by norm_num : 1125000 ≤ 300 ^ 15).trans (hs15_ge.trans hlo)
  have ht3 : 3 ≤ t := by
    have h1 : 1 ≤ s ^ 7 := Nat.one_le_pow 7 s hs_pos
    calc
      3 = 3 * 1 := by ring
      _ ≤ A * s ^ 7 := Nat.mul_le_mul hA h1
  have ht_lo : n ^ 7 ≤ t ^ 15 := by
    have hmul : 10 ^ 7 * n ^ 7 ≤ 10 ^ 7 * t ^ 15 := by
      have hc : 11 ^ 7 ≤ 10 ^ 7 * A ^ 15 := by
        calc
          11 ^ 7 ≤ 10 ^ 7 * 3 ^ 15 := by norm_num
          _ ≤ 10 ^ 7 * A ^ 15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 15)
      calc
        10 ^ 7 * n ^ 7 = (10 * n) ^ 7 := by ring
        _ ≤ (11 * s ^ 15) ^ 7 := Nat.pow_le_pow_left h10n 7
        _ = 11 ^ 7 * s ^ 105 := by ring
        _ ≤ (10 ^ 7 * A ^ 15) * s ^ 105 := Nat.mul_le_mul_right _ hc
        _ = 10 ^ 7 * t ^ 15 := by dsimp [t]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 10 ^ 7)
  have ht_hi : t ^ 15 ≤ A ^ 15 * n ^ 7 := by
    calc
      t ^ 15 = A ^ 15 * (s ^ 15) ^ 7 := by dsimp [t]; ring
      _ ≤ A ^ 15 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 7)
  have hJ4 : 4 ≤ J :=
    (by norm_num : 4 ≤ 300 ^ 12).trans (Nat.pow_le_pow_left hs 12)
  have hJD : 4 * D ≤ J ^ 2 := by
    have h4M : 4 ≤ M := (by decide : 4 ≤ 3600000000).trans hM_ge_36
    calc
      4 * D ≤ M * D := Nat.mul_le_mul_right D h4M
      _ ≤ s ^ 23 := hMD
      _ = s ^ 23 * 1 := by ring
      _ ≤ s ^ 23 * s := Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 1 ≤ 300) hs)
      _ = J ^ 2 := by dsimp [J]; ring
  have hjoin : 6 * n * J ≤ L ^ 2 := by
    have hmul : 10 * (6 * n * J) ≤ 10 * L ^ 2 := by
      have hcoeff : 66 ≤ 10 * 225 ^ 2 * s :=
        (by decide : 66 ≤ 10 * 225 ^ 2 * 300).trans (Nat.mul_le_mul_left _ hs)
      calc
        10 * (6 * n * J) = 6 * (10 * n) * s ^ 12 := by dsimp [J]; ring
        _ ≤ 6 * (11 * s ^ 15) * s ^ 12 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h10n)
        _ = 66 * s ^ 27 := by ring
        _ ≤ (10 * 225 ^ 2 * s) * s ^ 27 := Nat.mul_le_mul_right _ hcoeff
        _ = 10 * L ^ 2 := by dsimp [L]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 10)
  have hlatt : (6 * n) ^ 6 * 9830400 * (Δ + 1) ≤ t ^ 6 * L ^ 4 := by
    have hD1 : Δ + 1 ≤ 2 * s ^ 8 := by
      have h1 : 1 ≤ s ^ 8 := Nat.one_le_pow 8 s hs_pos
      calc
        Δ + 1 = s ^ 8 + 1 := rfl
        _ ≤ s ^ 8 + s ^ 8 := Nat.add_le_add_left h1 _
        _ = 2 * s ^ 8 := by ring
    have hcoeff : 6 ^ 6 * 9830400 * 2 * 2 ≤ A ^ 6 * 225 ^ 4 := by
      calc
        6 ^ 6 * 9830400 * 2 * 2 ≤ 3 ^ 6 * 225 ^ 4 := by norm_num
        _ ≤ A ^ 6 * 225 ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 6)
    calc
      (6 * n) ^ 6 * 9830400 * (Δ + 1)
          = 6 ^ 6 * 9830400 * n ^ 6 * (Δ + 1) := by ring
      _ ≤ 6 ^ 6 * 9830400 * (2 * s ^ 90) * (2 * s ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hn6) hD1
      _ = (6 ^ 6 * 9830400 * 2 * 2) * s ^ 98 := by ring
      _ ≤ (A ^ 6 * 225 ^ 4) * s ^ 98 := Nat.mul_le_mul_right _ hcoeff
      _ = t ^ 6 * L ^ 4 := by dsimp [t, L]; ring
  have hbilN : 1000000000 ≤ n :=
    (by norm_num : 1000000000 ≤ 300 ^ 15).trans hn
  have hbilD : 1000000000 * D ≤ n ^ 2 := by
    have h10_9 : 1000000000 ≤ M := (by decide : 1000000000 ≤ 3600000000).trans hM_ge_36
    have hs23_30 : s ^ 23 ≤ s ^ 30 := Nat.pow_le_pow_right hs_pos (by decide : 23 ≤ 30)
    calc
      1000000000 * D ≤ M * D := Nat.mul_le_mul_right D h10_9
      _ ≤ s ^ 23 := hMD
      _ ≤ s ^ 30 := hs23_30
      _ = (s ^ 15) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hlo 2
  refine ⟨s, t, L, Δ, J, hs, hlo, hhi, rfl, rfl, rfl, rfl,
    ht3, ht_lo, ht_hi, hJ4, hJD, hjoin, hlatt, h10n, hMD, hbilN, hbilD, ?_⟩
  intro u N_nc N_rare hu hnc hrare
  -- Bound 3000000 * u ≤ 9 * n ^ 2 (weights: 5 strip + 1 bad + 3 rich)
  have hu_b : 3000000 * u ≤ 9 * n ^ 2 := by
    have hstrip_part : 3000000 * (540 * t * (Δ + 1) * D) ≤ 5 * (Δ + 1) * n ^ 2 := by
      have hmul : M * (3000000 * (540 * t * (Δ + 1) * D)) ≤ M * (5 * (Δ + 1) * n ^ 2) := by
        have hc : 3000000 * 540 * A ≤ 5 * M := by
          calc
            3000000 * 540 * A = 1620000000 * A := by ring
            _ ≤ 5 * (1200000000 * A) := by
                  have : 1620000000 ≤ 6000000000 := by decide
                  calc
                    1620000000 * A ≤ 6000000000 * A := Nat.mul_le_mul_right A this
                    _ = 5 * (1200000000 * A) := by ring
            _ ≤ 5 * M := Nat.mul_le_mul_left 5 hM
        calc
          M * (3000000 * (540 * t * (Δ + 1) * D))
              = (3000000 * 540 * A) * (M * D) * ((Δ + 1) * s ^ 7) := by dsimp [t]; ring
          _ ≤ (5 * M) * s ^ 23 * ((Δ + 1) * s ^ 7) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hMD)
          _ = M * (5 * (Δ + 1) * (s ^ 15) ^ 2) := by ring
          _ ≤ M * (5 * (Δ + 1) * n ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2))
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    have hbad_part : 3000000 * (108 * n * D) ≤ 1 * (Δ + 1) * n ^ 2 := by
      have hmul : M * (3000000 * (108 * n * D)) ≤ M * (1 * (Δ + 1) * n ^ 2) := by
        have hc : 3000000 * 108 ≤ M := (by norm_num : 3000000 * 108 ≤ 3600000000).trans hM_ge_36
        have hΔ_le : s ^ 8 ≤ Δ + 1 := Nat.le_succ _
        calc
          M * (3000000 * (108 * n * D))
              = (3000000 * 108) * (M * D) * n := by ring
          _ ≤ M * s ^ 23 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul hc hMD)
          _ = M * (s ^ 8 * (s ^ 15 * n)) := by ring
          _ ≤ M * ((Δ + 1) * (n * n)) :=
                Nat.mul_le_mul_left M (Nat.mul_le_mul hΔ_le (Nat.mul_le_mul_right n hlo))
          _ = M * (1 * (Δ + 1) * n ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    have hrich_part : 3000000 * (6 * (Δ + 1) * rich) ≤ 3 * (Δ + 1) * n ^ 2 := by
      calc
        3000000 * (6 * (Δ + 1) * rich) = 3 * (Δ + 1) * (6000000 * rich) := by ring
        _ ≤ 3 * (Δ + 1) * n ^ 2 := Nat.mul_le_mul_left _ hrich
    have hmul : (Δ + 1) * (3000000 * u) ≤ (Δ + 1) * (9 * n ^ 2) := by
      calc
        (Δ + 1) * (3000000 * u)
            = 3000000 * ((Δ + 1) * u) := by ring
        _ ≤ 3000000 * (540 * t * (Δ + 1) * D + 108 * n * D + 6 * (Δ + 1) * rich) :=
              Nat.mul_le_mul_left _ hu
        _ = 3000000 * (540 * t * (Δ + 1) * D) + 3000000 * (108 * n * D) +
              3000000 * (6 * (Δ + 1) * rich) := by ring
        _ ≤ 5 * (Δ + 1) * n ^ 2 + 1 * (Δ + 1) * n ^ 2 + 3 * (Δ + 1) * n ^ 2 :=
              Nat.add_le_add (Nat.add_le_add hstrip_part hbad_part) hrich_part
        _ = (Δ + 1) * (9 * n ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos Δ)
  -- Bound 3000000 * N_nc ≤ 1 * n ^ 2
  have hnc_b : 3000000 * N_nc ≤ n ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hmul : t ^ 2 * M ^ 3 * (3000000 * N_nc) ^ 2 ≤ t ^ 2 * M ^ 3 * (n ^ 2) ^ 2 := by
      have hc : 3000000 ^ 2 * 1000 ≤ A ^ 2 * M ^ 3 * s ^ 5 := by
        have h1 : 3000000 ^ 2 * 1000 ≤ 3 ^ 2 * 3600000000 ^ 3 * 300 ^ 5 := by norm_num
        have h2 : 3 ^ 2 * 3600000000 ^ 3 * 300 ^ 5 ≤ A ^ 2 * M ^ 3 * s ^ 5 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) (Nat.pow_le_pow_left hM_ge_36 3))
            (Nat.pow_le_pow_left hs 5)
        exact h1.trans h2
      calc
        t ^ 2 * M ^ 3 * (3000000 * N_nc) ^ 2
            = 3000000 ^ 2 * M ^ 3 * (t ^ 2 * N_nc ^ 2) := by ring
        _ ≤ 3000000 ^ 2 * M ^ 3 * (1000 * D ^ 3) := Nat.mul_le_mul_left _ hnc
        _ = (3000000 ^ 2 * 1000) * (M * D) ^ 3 := by ring
        _ ≤ (A ^ 2 * M ^ 3 * s ^ 5) * (s ^ 23) ^ 3 :=
              Nat.mul_le_mul hc (Nat.pow_le_pow_left hMD 3)
        _ = t ^ 2 * M ^ 3 * ((s ^ 15) ^ 2) ^ 2 := by dsimp [t]; ring
        _ ≤ t ^ 2 * M ^ 3 * (n ^ 2) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hlo 2) 2)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos ht_pos 2) (pow_pos hM_pos 3))
  -- Bound 3000000 * N_rare ≤ 3 * n ^ 2
  have hrare_b : 3000000 * N_rare ≤ 3 * n ^ 2 := by
    have hmul : t * M * (3000000 * N_rare) ≤ t * M * (3 * n ^ 2) := by
      have hc : 3000000 * 16 * 225 ≤ 3 * A * M := by
        calc
          3000000 * 16 * 225 ≤ 3 * 3 * 3600000000 := by norm_num
          _ ≤ 3 * A * M :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 3 hA) hM_ge_36
      calc
        t * M * (3000000 * N_rare)
            = 3000000 * M * (t * N_rare) := by ring
        _ ≤ 3000000 * M * (16 * L * D) := Nat.mul_le_mul_left _ hrare
        _ = (3000000 * 16 * 225) * (M * D) * s ^ 14 := by dsimp [L]; ring
        _ ≤ (3 * A * M) * s ^ 23 * s ^ 14 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hMD)
        _ = t * M * (3 * (s ^ 15) ^ 2) := by dsimp [t]; ring
        _ ≤ t * M * (3 * n ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hlo 2))
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos ht_pos hM_pos)
  -- Bound 2250000 * n ≤ 2 * n ^ 2
  have h3n_b : 2250000 * n ≤ 2 * n ^ 2 := by
    calc
      2250000 * n = 2 * (1125000 * n) := by ring
      _ ≤ 2 * (n * n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n hn_ge_1125000)
      _ = 2 * n ^ 2 := by ring
  -- Combine weights: 9 + 1 + 3 + 2 = 15
  have h15 : 15 * (50000 * (4 * (u + N_nc + N_rare) + 3 * n)) ≤ 15 * n ^ 2 := by
    calc
      15 * (50000 * (4 * (u + N_nc + N_rare) + 3 * n))
          = 3000000 * u + 3000000 * N_nc + 3000000 * N_rare + 2250000 * n := by ring
      _ ≤ 9 * n ^ 2 + n ^ 2 + 3 * n ^ 2 + 2 * n ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu_b hnc_b) hrare_b) h3n_b
      _ = 15 * n ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left h15 (by decide : 0 < 15)

/-- Non-circular window multiplier `A ≥ 3` absorbing the `C₁` sweep tail term. -/
def scaleA (C₁ : ℕ) : ℕ := max 3 (192000000 * C₁)

/-- Non-circular budget ratio threshold `K ≥ 30000` absorbing the `C₂` sweep tail term. -/
def scaleK (C₂ : ℕ) : ℕ := max 30000 (38976000000 * C₂)

/-- Non-circular defect scale `M ≥ max(1200000000 * scaleA C₁, 2 * scaleK C₂)`. -/
def scaleM (C₁ C₂ : ℕ) : ℕ := max (1200000000 * scaleA C₁) (2 * scaleK C₂)

/-- Non-circular endpoint defect constant `C_ε = 10 * scaleM C₁ C₂ ^ 15`. -/
def scaleC (C₁ C₂ : ℕ) : ℕ := 10 * scaleM C₁ C₂ ^ 15

/-- Non-circular sample-size threshold `N₀ = max(300 ^ 15, scaleK C₂)`. -/
def scaleN (C₂ : ℕ) : ℕ := max (300 ^ 15) (scaleK C₂)

theorem three_le_scaleA (C₁ : ℕ) : 3 ≤ scaleA C₁ := le_max_left _ _

theorem le_scaleA (C₁ : ℕ) : 192000000 * C₁ ≤ scaleA C₁ := le_max_right _ _

theorem thirty_thousand_le_scaleK (C₂ : ℕ) : 30000 ≤ scaleK C₂ := le_max_left _ _

theorem le_scaleK (C₂ : ℕ) : 38976000000 * C₂ ≤ scaleK C₂ := le_max_right _ _

theorem mul_scaleA_le_scaleM (C₁ C₂ : ℕ) : 1200000000 * scaleA C₁ ≤ scaleM C₁ C₂ :=
  le_max_left _ _

theorem two_mul_scaleK_le_scaleM (C₁ C₂ : ℕ) : 2 * scaleK C₂ ≤ scaleM C₁ C₂ :=
  le_max_right _ _

theorem three_hundred_pow_le_scaleN (C₂ : ℕ) : 300 ^ 15 ≤ scaleN C₂ := le_max_left _ _

theorem scaleK_le_scaleN (C₂ : ℕ) : scaleK C₂ ≤ scaleN C₂ := le_max_right _ _

theorem scaleM_pos (C₁ C₂ : ℕ) : 0 < scaleM C₁ C₂ := by
  have h1 : 0 < 1200000000 * scaleA C₁ :=
    Nat.mul_pos (by decide : 0 < 1200000000)
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) (three_le_scaleA C₁))
  exact Nat.lt_of_lt_of_le h1 (mul_scaleA_le_scaleM C₁ C₂)

theorem scaleC_pos (C₁ C₂ : ℕ) : 0 < scaleC C₁ C₂ :=
  Nat.mul_pos (by decide : 0 < 10) (pow_pos (scaleM_pos C₁ C₂) 15)

theorem billion_le_scaleN (C₂ : ℕ) : 1000000000 ≤ scaleN C₂ :=
  (by norm_num : 1000000000 ≤ 300 ^ 15).trans (three_hundred_pow_le_scaleN C₂)

theorem billion_pow_le_scaleC (C₁ C₂ : ℕ) : 1000000000 ^ 15 ≤ scaleC C₁ C₂ := by
  have hM : 1000000000 ≤ scaleM C₁ C₂ := by
    calc
      1000000000 ≤ 1200000000 * 3 := by decide
      _ ≤ 1200000000 * scaleA C₁ := Nat.mul_le_mul_left _ (three_le_scaleA C₁)
      _ ≤ scaleM C₁ C₂ := mul_scaleA_le_scaleM C₁ C₂
  exact (Nat.pow_le_pow_left hM 15).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))

end Orchard.Grid

namespace Orchard.RealRows.TheoremC

/-- Exact generalization of `Phase7Recovery.size_of_small_ratio` to arbitrary `K ≥ 1`:
whenever `K ≤ S.card` and `2 * K * defects S ≤ S.card ^ 2`, we have `K * budget S ≤ S.card`. -/
theorem budget_mul_le_of_ratio {S : Finset Point} {K : ℕ}
    (hK : 1 ≤ K) (hn : K ≤ S.card) (hd : 2 * K * defects S ≤ S.card ^ 2) :
    K * budget S ≤ S.card := by
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 1) hK
  have hn_pos : 0 < S.card := Nat.lt_of_lt_of_le hK_pos hn
  have hdiv_pos : 1 ≤ S.card / K := Nat.div_pos hn hK_pos
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hK_pos, ceiling hn_pos hdiv_pos]
  have hrem : S.card ≤ 2 * K * (S.card / K) := by
    have hmod : S.card % K < K := Nat.mod_lt S.card hK_pos
    have hmod_le : S.card % K ≤ K * (S.card / K) :=
      (Nat.le_of_lt hmod).trans (Nat.le_mul_of_pos_right K hdiv_pos)
    have hdiv_eq : K * (S.card / K) + S.card % K = S.card := Nat.div_add_mod S.card K
    calc
      S.card = K * (S.card / K) + S.card % K := hdiv_eq.symm
      _ ≤ K * (S.card / K) + K * (S.card / K) := Nat.add_le_add_left hmod_le _
      _ = 2 * K * (S.card / K) := by ring
  have hmul : 2 * K * defects S ≤ 2 * K * (S.card / K * S.card) := by
    calc
      2 * K * defects S ≤ S.card ^ 2 := hd
      _ = S.card * S.card := by ring
      _ ≤ (2 * K * (S.card / K)) * S.card := Nat.mul_le_mul_right S.card hrem
      _ = 2 * K * (S.card / K * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by decide : 0 < 2) hK_pos)

/-- Bridges the dyadic 9-DOF tail inequality at `t = scaleA C₁ * s ^ 7` directly to the
Phase 7.1B rich-pair budget `6000000 * mass ≤ S.card ^ 2`. -/
theorem rich_mass_le_of_tail {S : Finset Point} {C₁ C₂ mass s t : ℕ}
    (hn : Grid.scaleN C₂ ≤ S.card)
    (hD : Grid.scaleC C₁ C₂ * defects S ^ 15 ≤ S.card ^ 23)
    (hs : 300 ≤ s) (hlo : s ^ 15 ≤ S.card) (hhi : S.card ≤ (s + 1) ^ 15)
    (ht : t = Grid.scaleA C₁ * s ^ 7)
    (htail : (t + 3) ^ 15 * mass ≤
      8 * C₁ * S.card ^ 9 + 16 * C₂ * S.card * (203 * budget S) * (t + 3) ^ 15) :
    6000000 * mass ≤ S.card ^ 2 := by
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le (by decide : 0 < 300) hs
  have hMD : Grid.scaleM C₁ C₂ * defects S ≤ s ^ 23 :=
    Grid.defect_scale15 hs hhi hD
  have hK_ge1 : 1 ≤ Grid.scaleK C₂ :=
    (by decide : 1 ≤ 30000).trans (Grid.thirty_thousand_le_scaleK C₂)
  have hK_le_n : Grid.scaleK C₂ ≤ S.card := (Grid.scaleK_le_scaleN C₂).trans hn
  have hK_def : 2 * Grid.scaleK C₂ * defects S ≤ S.card ^ 2 := by
    have hs23_30 : s ^ 23 ≤ s ^ 30 := Nat.pow_le_pow_right hs_pos (by decide : 23 ≤ 30)
    calc
      2 * Grid.scaleK C₂ * defects S
          ≤ Grid.scaleM C₁ C₂ * defects S :=
            Nat.mul_le_mul_right _ (Grid.two_mul_scaleK_le_scaleM C₁ C₂)
      _ ≤ s ^ 23 := hMD
      _ ≤ s ^ 30 := hs23_30
      _ = (s ^ 15) ^ 2 := by ring
      _ ≤ S.card ^ 2 := Nat.pow_le_pow_left hlo 2
  have hK_bud : Grid.scaleK C₂ * budget S ≤ S.card :=
    budget_mul_le_of_ratio hK_ge1 hK_le_n hK_def
  have hn7 : S.card ^ 7 ≤ 2 * s ^ 105 := Grid.scale15_pow_seven hs hhi
  have hA15 : 192000000 * C₁ ≤ Grid.scaleA C₁ ^ 15 :=
    (Grid.le_scaleA C₁).trans (Nat.le_self_pow (by decide : 15 ≠ 0) (Grid.scaleA C₁))
  have ht_le_t3 : t ^ 15 ≤ (t + 3) ^ 15 := Nat.pow_le_pow_left (Nat.le_add_right t 3) 15
  have hterm1 : 12000000 * (8 * C₁ * S.card ^ 9) ≤ S.card ^ 2 * (t + 3) ^ 15 := by
    calc
      12000000 * (8 * C₁ * S.card ^ 9)
          = 96000000 * C₁ * S.card ^ 2 * S.card ^ 7 := by ring
      _ ≤ 96000000 * C₁ * S.card ^ 2 * (2 * s ^ 105) := Nat.mul_le_mul_left _ hn7
      _ = (192000000 * C₁) * s ^ 105 * S.card ^ 2 := by ring
      _ ≤ Grid.scaleA C₁ ^ 15 * s ^ 105 * S.card ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA15)
      _ = S.card ^ 2 * t ^ 15 := by rw [ht]; ring
      _ ≤ S.card ^ 2 * (t + 3) ^ 15 := Nat.mul_le_mul_left _ ht_le_t3
  have hterm2 :
      12000000 * (16 * C₂ * S.card * (203 * budget S) * (t + 3) ^ 15) ≤
        S.card ^ 2 * (t + 3) ^ 15 := by
    calc
      12000000 * (16 * C₂ * S.card * (203 * budget S) * (t + 3) ^ 15)
          = (38976000000 * C₂) * budget S * S.card * (t + 3) ^ 15 := by ring
      _ ≤ Grid.scaleK C₂ * budget S * S.card * (t + 3) ^ 15 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Grid.le_scaleK C₂)))
      _ ≤ S.card * S.card * (t + 3) ^ 15 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_bud)
      _ = S.card ^ 2 * (t + 3) ^ 15 := by ring
  have hmul : 2 * (t + 3) ^ 15 * (6000000 * mass) ≤ 2 * (t + 3) ^ 15 * S.card ^ 2 := by
    calc
      2 * (t + 3) ^ 15 * (6000000 * mass)
          = 12000000 * ((t + 3) ^ 15 * mass) := by ring
      _ ≤ 12000000 * (8 * C₁ * S.card ^ 9 +
            16 * C₂ * S.card * (203 * budget S) * (t + 3) ^ 15) :=
            Nat.mul_le_mul_left _ htail
      _ = 12000000 * (8 * C₁ * S.card ^ 9) +
            12000000 * (16 * C₂ * S.card * (203 * budget S) * (t + 3) ^ 15) := by ring
      _ ≤ S.card ^ 2 * (t + 3) ^ 15 + S.card ^ 2 * (t + 3) ^ 15 :=
            Nat.add_le_add hterm1 hterm2
      _ = 2 * (t + 3) ^ 15 * S.card ^ 2 := by ring
  have hpos : 0 < 2 * (t + 3) ^ 15 :=
    Nat.mul_pos (by decide : 0 < 2) (pow_pos (Nat.succ_pos _) 15)
  exact Nat.le_of_mul_le_mul_left hmul hpos

#print axioms Grid.scale15_pow_seven
#print axioms Grid.phase7_endpoint_for_scale
#print axioms Grid.scaleC_pos
#print axioms Grid.billion_le_scaleN
#print axioms Grid.billion_pow_le_scaleC
#print axioms budget_mul_le_of_ratio
#print axioms rich_mass_le_of_tail

end Orchard.RealRows.TheoremC
