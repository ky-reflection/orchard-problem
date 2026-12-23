import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Pure `ℕ` finite polynomial parameter budgets for Orchard Problem Phase 7.1B (23/15). -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.Grid

/-- Zero-excess overlap bound in pure `ℕ` (no `ℝ` or `Real.sqrt`):
from `((u - J) * t)^6 ≤ C_ov * (m₁ * m₂)^4 * (Δ + 1)` with `L ≤ m₁, L ≤ m₂`,
the join budget `6 * n * J ≤ L^2` and lattice budget `6^6 * C_ov * n^6 * (Δ + 1) ≤ t^6 * L^4`
force `3 * n * u ≤ m₁ * m₂` (giving `totalExcess = 0`). -/
theorem overlap_zero_excess {n t L Δ J C_ov m₁ m₂ u : ℕ}
    (ht : 0 < t) (hm₁ : L ≤ m₁) (hm₂ : L ≤ m₂)
    (hov : ((u - J) * t) ^ 6 ≤ C_ov * (m₁ * m₂) ^ 4 * (Δ + 1))
    (hJ : 6 * n * J ≤ L ^ 2)
    (hL : 6 ^ 6 * C_ov * n ^ 6 * (Δ + 1) ≤ t ^ 6 * L ^ 4) :
    3 * n * u ≤ m₁ * m₂ := by
  have hLm : L ^ 2 ≤ m₁ * m₂ := by
    rw [sq]
    exact Nat.mul_le_mul hm₁ hm₂
  by_cases hsmall : u ≤ 2 * J
  · calc
      3 * n * u ≤ 3 * n * (2 * J) := Nat.mul_le_mul_left _ hsmall
      _ = 6 * n * J := by ring
      _ ≤ L ^ 2 := hJ
      _ ≤ m₁ * m₂ := hLm
  · have hu : u ≤ 2 * (u - J) := by omega
    have hL4 : L ^ 4 ≤ (m₁ * m₂) ^ 2 := by
      have h2 := Nat.pow_le_pow_left hLm 2
      rwa [← pow_mul] at h2
    have hpow : (3 * n * u * t) ^ 6 ≤ (m₁ * m₂ * t) ^ 6 := by
      calc
        (3 * n * u * t) ^ 6
            ≤ (3 * n * (2 * (u - J)) * t) ^ 6 := by
              refine Nat.pow_le_pow_left ?_ 6
              exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left (3 * n) hu)
        _ = 6 ^ 6 * n ^ 6 * ((u - J) * t) ^ 6 := by ring
        _ ≤ 6 ^ 6 * n ^ 6 * (C_ov * (m₁ * m₂) ^ 4 * (Δ + 1)) :=
              Nat.mul_le_mul_left _ hov
        _ = (6 ^ 6 * C_ov * n ^ 6 * (Δ + 1)) * (m₁ * m₂) ^ 4 := by ring
        _ ≤ (t ^ 6 * L ^ 4) * (m₁ * m₂) ^ 4 := Nat.mul_le_mul_right _ hL
        _ ≤ (t ^ 6 * (m₁ * m₂) ^ 2) * (m₁ * m₂) ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL4)
        _ = (m₁ * m₂ * t) ^ 6 := by ring
    have hmul : 3 * n * u * t ≤ m₁ * m₂ * t :=
      (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp hpow
    exact Nat.le_of_mul_le_mul_right hmul ht

/-- Existence of integer 15th-root scale `s = ⌊n^{1/15}⌋` with `s₀ ≤ s`. -/
theorem exists_scale15 {n s₀ : ℕ} (hn : s₀ ^ 15 ≤ n) :
    ∃ s : ℕ, s₀ ≤ s ∧ s ^ 15 ≤ n ∧ n ≤ (s + 1) ^ 15 := by
  let I := (range (n + 1)).filter fun j => j ^ 15 ≤ n
  have hle : s₀ ≤ n := (Nat.le_self_pow (by decide : 15 ≠ 0) s₀).trans hn
  have hmem : s₀ ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩
  let s := I.max' ⟨s₀, hmem⟩
  have hs₀ : s₀ ≤ s := le_max' I s₀ hmem
  have hslo : s ^ 15 ≤ n := (mem_filter.mp (max'_mem I ⟨s₀, hmem⟩)).2
  have hshi : n < (s + 1) ^ 15 := by
    by_contra! hge
    have hlt : s + 1 ≤ n := (Nat.le_self_pow (by decide : 15 ≠ 0) (s + 1)).trans hge
    have hmem' : s + 1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), hge⟩
    exact Nat.not_succ_le_self s (le_max' I (s + 1) hmem')
  exact ⟨s, hs₀, hslo, hshi.le⟩

/-- Rounding inequalities for `s = ⌊n^{1/15}⌋` when `300 ≤ s`. -/
theorem scale15_rounding {n s : ℕ} (hs : 300 ≤ s) (hhi : n ≤ (s + 1) ^ 15) :
    10 * n ≤ 11 * s ^ 15 ∧ n ^ 6 ≤ 2 * s ^ 90 ∧ n ^ 23 ≤ 10 * s ^ 345 := by
  have hstep : 300 * (s + 1) ≤ 301 * s := by omega
  have h15 : 10 * n ≤ 11 * s ^ 15 := by
    have hpow := Nat.pow_le_pow_left hstep 15
    have hnum : 10 * 301 ^ 15 ≤ 11 * 300 ^ 15 := by norm_num
    have hmul : 300 ^ 15 * (10 * n) ≤ 300 ^ 15 * (11 * s ^ 15) := by
      calc
        300 ^ 15 * (10 * n)
            ≤ 300 ^ 15 * (10 * (s + 1) ^ 15) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhi)
        _ = 10 * (300 * (s + 1)) ^ 15 := by ring
        _ ≤ 10 * (301 * s) ^ 15 := Nat.mul_le_mul_left _ hpow
        _ = (10 * 301 ^ 15) * s ^ 15 := by ring
        _ ≤ (11 * 300 ^ 15) * s ^ 15 := Nat.mul_le_mul_right _ hnum
        _ = 300 ^ 15 * (11 * s ^ 15) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have h6 : n ^ 6 ≤ 2 * s ^ 90 := by
    have hpow := Nat.pow_le_pow_left h15 6
    have hnum : 11 ^ 6 ≤ 2 * 10 ^ 6 := by norm_num
    have hmul : 10 ^ 6 * n ^ 6 ≤ 10 ^ 6 * (2 * s ^ 90) := by
      calc
        10 ^ 6 * n ^ 6 = (10 * n) ^ 6 := by ring
        _ ≤ (11 * s ^ 15) ^ 6 := hpow
        _ = 11 ^ 6 * s ^ 90 := by ring
        _ ≤ (2 * 10 ^ 6) * s ^ 90 := Nat.mul_le_mul_right _ hnum
        _ = 10 ^ 6 * (2 * s ^ 90) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have h23 : n ^ 23 ≤ 10 * s ^ 345 := by
    have hpow := Nat.pow_le_pow_left h15 23
    have hnum : 11 ^ 23 ≤ 10 * 10 ^ 23 := by norm_num
    have hmul : 10 ^ 23 * n ^ 23 ≤ 10 ^ 23 * (10 * s ^ 345) := by
      calc
        10 ^ 23 * n ^ 23 = (10 * n) ^ 23 := by ring
        _ ≤ (11 * s ^ 15) ^ 23 := hpow
        _ = 11 ^ 23 * s ^ 345 := by ring
        _ ≤ (10 * 10 ^ 23) * s ^ 345 := Nat.mul_le_mul_right _ hnum
        _ = 10 ^ 23 * (10 * s ^ 345) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  exact ⟨h15, h6, h23⟩

/-- Extracts `M * D ≤ s ^ 23` directly from the endpoint defect inequality
`10 * M ^ 15 * D ^ 15 ≤ n ^ 23`. -/
theorem defect_scale15 {n s D M : ℕ} (hs : 300 ≤ s) (hhi : n ≤ (s + 1) ^ 15)
    (hD : 10 * M ^ 15 * D ^ 15 ≤ n ^ 23) :
    M * D ≤ s ^ 23 := by
  have h23 := (scale15_rounding hs hhi).2.2
  have h15 : (M * D) ^ 15 ≤ (s ^ 23) ^ 15 := by
    have hmul : 10 * (M * D) ^ 15 ≤ 10 * (s ^ 23) ^ 15 := by
      calc
        10 * (M * D) ^ 15 = 10 * M ^ 15 * D ^ 15 := by ring
        _ ≤ n ^ 23 := hD
        _ ≤ 10 * s ^ 345 := h23
        _ = 10 * (s ^ 23) ^ 15 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 10)
  exact (Nat.pow_le_pow_iff_left (by decide : 15 ≠ 0)).mp h15

/-- Combines the six uncovered budgets (`base ≤ n^2 / 10^6` and five losses each
`≤ n^2 / 1500000`) plus `3 * n` into the `FiniteAdditive` threshold
`50000 * (4 * uncovered + 3 * n) ≤ n ^ 2`. -/
theorem budget_combine {n base l₁ l₂ l₃ l₄ l₅ uncovered : ℕ}
    (hn : 1125000 ≤ n)
    (hb : 1000000 * base ≤ n ^ 2)
    (h1 : 1500000 * l₁ ≤ n ^ 2)
    (h2 : 1500000 * l₂ ≤ n ^ 2)
    (h3 : 1500000 * l₃ ≤ n ^ 2)
    (h4 : 1500000 * l₄ ≤ n ^ 2)
    (h5 : 1500000 * l₅ ≤ n ^ 2)
    (hunc : uncovered ≤ base + l₁ + l₂ + l₃ + l₄ + l₅) :
    50000 * (4 * uncovered + 3 * n) ≤ n ^ 2 := by
  have h3n : 1125000 * n ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right n hn
  have h15 : 15 * (50000 * (4 * uncovered + 3 * n)) ≤ 15 * n ^ 2 := by
    have hstep : 3000000 * uncovered ≤ 3000000 * (base + l₁ + l₂ + l₃ + l₄ + l₅) :=
      Nat.mul_le_mul_left _ hunc
    linarith
  exact Nat.le_of_mul_le_mul_left h15 (by decide : 0 < 15)

/-- Bundled pure-`ℕ` finite budget certificate for Phase 7.1B (all division-free). -/
structure Phase7BudgetCert (n D t L Δ J C_ov base bad rare tri strip wit uncovered : ℕ) : Prop where
  t_pos : 0 < t
  t_ge_six : 6 ≤ t
  window_sqrt : (t + 3) ^ 2 ≤ n
  window_long : (t + 3) ^ 5000 ≤ n ^ 2499
  J_ge_four : 4 ≤ J
  J_defect : 4 * D ≤ J ^ 2
  overlap_join : 6 * n * J ≤ L ^ 2
  overlap_lattice : 6 ^ 6 * C_ov * n ^ 6 * (Δ + 1) ≤ t ^ 6 * L ^ 4
  bad_budget : 1500000 * bad ≤ n ^ 2
  rare_budget : 1500000 * rare ≤ n ^ 2
  tri_budget : 1500000 * tri ≤ n ^ 2
  strip_budget : 1500000 * strip ≤ n ^ 2
  wit_budget : 1500000 * wit ≤ n ^ 2
  n_ge_200 : 200 ≤ n
  additive_threshold : 50000 * (4 * uncovered + 3 * n) ≤ n ^ 2

/-- Parametric finite polynomial budget theorem at scale `s = ⌊n^{1/15}⌋`:
for any positive constants `(C_ov, C_bad, C_strip, C_wit)` and integer scale coefficients
`(c_t, c_L, c_Delta, M)` satisfying the finite coefficient inequalities, all 11 Phase 7.1B
inequalities hold simultaneously (with `totalExcess = 0` and `50000 * (4 * uncovered + 3 * n) ≤ n^2`). -/
theorem phase7_finite_budget
    {n s D C_ov C_bad C_strip C_wit c_t c_L c_Delta M : ℕ}
    {base bad rare tri strip wit uncovered : ℕ}
    (hs : 300 ≤ s) (hlo : s ^ 15 ≤ n) (hhi : n ≤ (s + 1) ^ 15)
    (hD : 10 * M ^ 15 * D ^ 15 ≤ n ^ 23)
    (hct : 1 ≤ c_t)
    (hwin_sq : (c_t + 1) ^ 2 ≤ s)
    (hwin_long : (c_t + 1) ^ 5000 ≤ s ^ 2485)
    (hjoin_coeff : 66 ≤ 10 * c_L ^ 2 * s)
    (hlatt_coeff : 6 ^ 6 * C_ov * 2 * (c_Delta + 1) ≤ c_t ^ 6 * c_L ^ 4)
    (hM_bad : 1500000 * C_bad ≤ c_Delta * M)
    (hM_rare : 1500000 * 16 * c_L ≤ c_t * M)
    (hM_strip : 3000000 * C_strip * c_t ≤ M)
    (hM_join : 4 ≤ M)
    (hM_tri : 1500000 ^ 2 * 4096 ≤ c_t ^ 2 * M ^ 3 * s ^ 5)
    (hstrip_n : 3000000 * C_strip * c_t ≤ s ^ 8)
    (hwit_s : 1500000 * C_wit ≤ c_t * s ^ 7)
    (hbase : 1000000 * base ≤ n ^ 2)
    (hbad : (c_Delta * s ^ 8 + 1) * bad ≤ C_bad * n * D)
    (hrare : (c_t * s ^ 7) * rare ≤ 16 * (c_L * s ^ 14) * D)
    (htri : (c_t * s ^ 7) ^ 2 * tri ^ 2 ≤ 4096 * D ^ 3)
    (hstrip : strip ≤ C_strip * (c_t * s ^ 7) * (D + n))
    (hwit : (c_t * s ^ 7) * wit ≤ C_wit * n ^ 2)
    (hunc : uncovered ≤ base + bad + rare + tri + strip + wit) :
    Phase7BudgetCert n D (c_t * s ^ 7) (c_L * s ^ 14) (c_Delta * s ^ 8) (s ^ 12)
      C_ov base bad rare tri strip wit uncovered := by
  set t := c_t * s ^ 7
  set L := c_L * s ^ 14
  set Δ := c_Delta * s ^ 8
  set J := s ^ 12
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le (by decide : 0 < 300) hs
  have hs7_pos : 0 < s ^ 7 := pow_pos hs_pos 7
  have ht_pos : 0 < t := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hct) hs7_pos
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 4) hM_join
  obtain ⟨h10n, hn6, _⟩ := scale15_rounding hs hhi
  have hMD : M * D ≤ s ^ 23 := defect_scale15 hs hhi hD
  have hs15_ge : 300 ^ 15 ≤ s ^ 15 := Nat.pow_le_pow_left hs 15
  have hn_large : 1125000 ≤ n := by
    have h1 : 1125000 ≤ 300 ^ 15 := by norm_num
    exact h1.trans (hs15_ge.trans hlo)
  -- 1. Window bounds
  have ht_six : 6 ≤ t := by
    have h1 : 6 ≤ s ^ 7 := by
      have : 6 ≤ 300 ^ 7 := by norm_num
      exact this.trans (Nat.pow_le_pow_left hs 7)
    calc
      6 ≤ 1 * s ^ 7 := by simpa using h1
      _ ≤ c_t * s ^ 7 := Nat.mul_le_mul_right _ hct
  have ht3 : t + 3 ≤ (c_t + 1) * s ^ 7 := by
    have h3 : 3 ≤ s ^ 7 := by
      have : 3 ≤ 300 ^ 7 := by norm_num
      exact this.trans (Nat.pow_le_pow_left hs 7)
    calc
      t + 3 = c_t * s ^ 7 + 3 := rfl
      _ ≤ c_t * s ^ 7 + s ^ 7 := Nat.add_le_add_left h3 _
      _ = (c_t + 1) * s ^ 7 := by ring
  have hwin1 : (t + 3) ^ 2 ≤ n := by
    calc
      (t + 3) ^ 2 ≤ ((c_t + 1) * s ^ 7) ^ 2 := Nat.pow_le_pow_left ht3 2
      _ = (c_t + 1) ^ 2 * s ^ 14 := by ring
      _ ≤ s * s ^ 14 := Nat.mul_le_mul_right _ hwin_sq
      _ = s ^ 15 := by ring
      _ ≤ n := hlo
  have hwin2 : (t + 3) ^ 5000 ≤ n ^ 2499 := by
    calc
      (t + 3) ^ 5000 ≤ ((c_t + 1) * s ^ 7) ^ 5000 := Nat.pow_le_pow_left ht3 5000
      _ = (c_t + 1) ^ 5000 * s ^ 35000 := by rw [mul_pow, ← pow_mul]
      _ ≤ s ^ 2485 * s ^ 35000 := Nat.mul_le_mul_right _ hwin_long
      _ = (s ^ 15) ^ 2499 := by rw [← pow_add, ← pow_mul]
      _ ≤ n ^ 2499 := Nat.pow_le_pow_left hlo 2499
  -- 2. Join bounds
  have hJ4 : 4 ≤ J := by
    have : 4 ≤ 300 ^ 12 := by norm_num
    exact this.trans (Nat.pow_le_pow_left hs 12)
  have hJD : 4 * D ≤ J ^ 2 := by
    calc
      4 * D ≤ M * D := Nat.mul_le_mul_right D hM_join
      _ ≤ s ^ 23 := hMD
      _ = s ^ 23 * 1 := by ring
      _ ≤ s ^ 23 * s := Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 1 ≤ 300) hs)
      _ = J ^ 2 := by dsimp [J]; ring
  have hjoin : 6 * n * J ≤ L ^ 2 := by
    have hmul : 10 * (6 * n * J) ≤ 10 * L ^ 2 := by
      calc
        10 * (6 * n * J) = 6 * (10 * n) * s ^ 12 := by dsimp [J]; ring
        _ ≤ 6 * (11 * s ^ 15) * s ^ 12 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h10n)
        _ = 66 * s ^ 27 := by ring
        _ ≤ (10 * c_L ^ 2 * s) * s ^ 27 := Nat.mul_le_mul_right _ hjoin_coeff
        _ = 10 * (c_L * s ^ 14) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 10)
  -- 3. Overlap lattice bound
  have hD1 : Δ + 1 ≤ (c_Delta + 1) * s ^ 8 := by
    have h1 : 1 ≤ s ^ 8 := Nat.one_le_pow 8 s hs_pos
    calc
      Δ + 1 = c_Delta * s ^ 8 + 1 := rfl
      _ ≤ c_Delta * s ^ 8 + s ^ 8 := Nat.add_le_add_left h1 _
      _ = (c_Delta + 1) * s ^ 8 := by ring
  have hlatt : 6 ^ 6 * C_ov * n ^ 6 * (Δ + 1) ≤ t ^ 6 * L ^ 4 := by
    calc
      6 ^ 6 * C_ov * n ^ 6 * (Δ + 1)
          ≤ 6 ^ 6 * C_ov * (2 * s ^ 90) * ((c_Delta + 1) * s ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hn6) hD1
      _ = (6 ^ 6 * C_ov * 2 * (c_Delta + 1)) * s ^ 98 := by ring
      _ ≤ (c_t ^ 6 * c_L ^ 4) * s ^ 98 := Nat.mul_le_mul_right _ hlatt_coeff
      _ = t ^ 6 * L ^ 4 := by dsimp [t, L]; ring
  -- 4. Individual losses (all division-free)
  have hbad_b : 1500000 * bad ≤ n ^ 2 := by
    have hmul : (Δ + 1) * M * (1500000 * bad) ≤ (Δ + 1) * M * n ^ 2 := by
      have hΔ_le : c_Delta * s ^ 8 ≤ Δ + 1 := Nat.le_succ _
      calc
        (Δ + 1) * M * (1500000 * bad)
            = 1500000 * M * ((Δ + 1) * bad) := by ring
        _ ≤ 1500000 * M * (C_bad * n * D) := Nat.mul_le_mul_left _ hbad
        _ = (1500000 * C_bad) * (M * D) * n := by ring
        _ ≤ (c_Delta * M) * s ^ 23 * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul hM_bad hMD)
        _ = (c_Delta * s ^ 8) * M * (s ^ 15 * n) := by ring
        _ ≤ (Δ + 1) * M * (n * n) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right M hΔ_le) (Nat.mul_le_mul_right n hlo)
        _ = (Δ + 1) * M * n ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos Δ) hM_pos)
  have hrare_b : 1500000 * rare ≤ n ^ 2 := by
    have hmul : t * M * (1500000 * rare) ≤ t * M * n ^ 2 := by
      calc
        t * M * (1500000 * rare)
            = 1500000 * M * (t * rare) := by ring
        _ ≤ 1500000 * M * (16 * L * D) := Nat.mul_le_mul_left _ hrare
        _ = (1500000 * 16 * c_L) * (M * D) * s ^ 14 := by dsimp [L]; ring
        _ ≤ (c_t * M) * s ^ 23 * s ^ 14 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hM_rare hMD)
        _ = t * M * (s ^ 15) ^ 2 := by dsimp [t]; ring
        _ ≤ t * M * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos ht_pos hM_pos)
  have htri_b : 1500000 * tri ≤ n ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hmul : t ^ 2 * M ^ 3 * (1500000 * tri) ^ 2 ≤ t ^ 2 * M ^ 3 * (n ^ 2) ^ 2 := by
      calc
        t ^ 2 * M ^ 3 * (1500000 * tri) ^ 2
            = 1500000 ^ 2 * M ^ 3 * (t ^ 2 * tri ^ 2) := by ring
        _ ≤ 1500000 ^ 2 * M ^ 3 * (4096 * D ^ 3) := Nat.mul_le_mul_left _ htri
        _ = (1500000 ^ 2 * 4096) * (M * D) ^ 3 := by ring
        _ ≤ (c_t ^ 2 * M ^ 3 * s ^ 5) * (s ^ 23) ^ 3 :=
              Nat.mul_le_mul hM_tri (Nat.pow_le_pow_left hMD 3)
        _ = t ^ 2 * M ^ 3 * ((s ^ 15) ^ 2) ^ 2 := by dsimp [t]; ring
        _ ≤ t ^ 2 * M ^ 3 * (n ^ 2) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hlo 2) 2)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos ht_pos 2) (pow_pos hM_pos 3))
  have hstrip_b : 1500000 * strip ≤ n ^ 2 := by
    have hD_part : 3000000 * (C_strip * t * D) ≤ n ^ 2 := by
      have hmul : M * (3000000 * (C_strip * t * D)) ≤ M * n ^ 2 := by
        calc
          M * (3000000 * (C_strip * t * D))
              = (3000000 * C_strip * c_t) * (M * D) * s ^ 7 := by dsimp [t]; ring
          _ ≤ M * s ^ 23 * s ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hM_strip hMD)
          _ = M * (s ^ 15) ^ 2 := by ring
          _ ≤ M * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2)
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    have hn_part : 3000000 * (C_strip * t * n) ≤ n ^ 2 := by
      calc
        3000000 * (C_strip * t * n)
            = (3000000 * C_strip * c_t) * s ^ 7 * n := by dsimp [t]; ring
        _ ≤ s ^ 8 * s ^ 7 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstrip_n)
        _ = s ^ 15 * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hlo
        _ = n ^ 2 := by ring
    have h2 : 2 * (1500000 * strip) ≤ 2 * n ^ 2 := by
      calc
        2 * (1500000 * strip) = 3000000 * strip := by ring
        _ ≤ 3000000 * (C_strip * t * (D + n)) := Nat.mul_le_mul_left 3000000 hstrip
        _ = 3000000 * (C_strip * t * D) + 3000000 * (C_strip * t * n) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add hD_part hn_part
        _ = 2 * n ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  have hwit_b : 1500000 * wit ≤ n ^ 2 := by
    have hmul : t * (1500000 * wit) ≤ t * n ^ 2 := by
      calc
        t * (1500000 * wit) = 1500000 * (t * wit) := by ring
        _ ≤ 1500000 * (C_wit * n ^ 2) := Nat.mul_le_mul_left _ hwit
        _ = (1500000 * C_wit) * n ^ 2 := by ring
        _ ≤ t * n ^ 2 := Nat.mul_le_mul_right _ hwit_s
    exact Nat.le_of_mul_le_mul_left hmul ht_pos
  have h200 : 200 ≤ n := (by decide : 200 ≤ 1125000).trans hn_large
  -- 5. Combine all budgets
  have hadd := budget_combine hn_large hbase hbad_b hrare_b htri_b hstrip_b hwit_b hunc
  exact ⟨ht_pos, ht_six, hwin1, hwin2, hJ4, hJD, hjoin, hlatt,
    hbad_b, hrare_b, htri_b, hstrip_b, hwit_b, h200, hadd⟩

/-- Concrete endpoint instantiation validated by `phase7-neon/budgets_7_1b.py`:
`C_ov = 9830400`, `C_bad = 64`, `C_strip = 32`, `C_wit = 36`,
`c_t = 6`, `c_L = 90`, `c_Delta = 1`, `M = 576000000`, `s₀ = 300`, `N₀ = 300 ^ 15`.
All numeric side-conditions are discharged once and for all. -/
theorem phase7_endpoint_budget
    {n D base bad rare tri strip wit uncovered : ℕ}
    (hn : 300 ^ 15 ≤ n)
    (hD : 10 * 576000000 ^ 15 * D ^ 15 ≤ n ^ 23)
    (hbase : 1000000 * base ≤ n ^ 2)
    (hunc : uncovered ≤ base + bad + rare + tri + strip + wit)
    (hloss : ∀ s : ℕ, 300 ≤ s → s ^ 15 ≤ n → n ≤ (s + 1) ^ 15 →
      (s ^ 8 + 1) * bad ≤ 64 * n * D ∧
      (6 * s ^ 7) * rare ≤ 16 * (90 * s ^ 14) * D ∧
      (6 * s ^ 7) ^ 2 * tri ^ 2 ≤ 4096 * D ^ 3 ∧
      strip ≤ 32 * (6 * s ^ 7) * (D + n) ∧
      (6 * s ^ 7) * wit ≤ 36 * n ^ 2) :
    ∃ t L Δ J : ℕ,
      Phase7BudgetCert n D t L Δ J 9830400 base bad rare tri strip wit uncovered := by
  obtain ⟨s, hs, hlo, hhi⟩ := exists_scale15 hn
  obtain ⟨hbad, hrare, htri, hstrip, hwit⟩ := hloss s hs hlo hhi
  refine ⟨6 * s ^ 7, 90 * s ^ 14, 1 * s ^ 8, s ^ 12, ?_⟩
  have hwin_sq : (6 + 1) ^ 2 ≤ s := (by decide : (6 + 1) ^ 2 ≤ 300).trans hs
  have hwin_long : (6 + 1) ^ 5000 ≤ s ^ 2485 := by
    have hsmall : (6 + 1) ^ 5 ≤ 300 ^ 2 := by norm_num
    have hpow : ((6 + 1) ^ 5) ^ 1000 ≤ (300 ^ 2) ^ 1000 := Nat.pow_le_pow_left hsmall 1000
    rw [← pow_mul, ← pow_mul] at hpow
    have hstep : 300 ^ 2000 ≤ 300 ^ 2485 :=
      Nat.pow_le_pow_right (by decide : 0 < 300) (by decide : 2000 ≤ 2485)
    exact (hpow.trans hstep).trans (Nat.pow_le_pow_left hs 2485)
  have hjoin_coeff : 66 ≤ 10 * 90 ^ 2 * s :=
    (by decide : 66 ≤ 10 * 90 ^ 2 * 300).trans (Nat.mul_le_mul_left _ hs)
  have hlatt_coeff : 6 ^ 6 * 9830400 * 2 * (1 + 1) ≤ 6 ^ 6 * 90 ^ 4 := by norm_num
  have hM_bad : 1500000 * 64 ≤ 1 * 576000000 := by norm_num
  have hM_rare : 1500000 * 16 * 90 ≤ 6 * 576000000 := by norm_num
  have hM_strip : 3000000 * 32 * 6 ≤ 576000000 := by norm_num
  have hM_join : 4 ≤ 576000000 := by norm_num
  have hM_tri : 1500000 ^ 2 * 4096 ≤ 6 ^ 2 * 576000000 ^ 3 * s ^ 5 := by
    have h1 : 1500000 ^ 2 * 4096 ≤ 6 ^ 2 * 576000000 ^ 3 * 300 ^ 5 := by norm_num
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 5))
  have hstrip_n : 3000000 * 32 * 6 ≤ s ^ 8 := by
    have h1 : 3000000 * 32 * 6 ≤ 300 ^ 8 := by norm_num
    exact h1.trans (Nat.pow_le_pow_left hs 8)
  have hwit_s : 1500000 * 36 ≤ 6 * s ^ 7 := by
    have h1 : 1500000 * 36 ≤ 6 * 300 ^ 7 := by norm_num
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 7))
  exact phase7_finite_budget hs hlo hhi hD (by decide)
    hwin_sq hwin_long hjoin_coeff hlatt_coeff hM_bad hM_rare hM_strip hM_join
    hM_tri hstrip_n hwit_s hbase (by simpa only [one_mul] using hbad) hrare htri hstrip hwit hunc

/-- Exact endpoint sample-size threshold for the proved Phase 7.1B Lean constants. -/
abbrev N_actual : ℕ := 300 ^ 15

/-- Exact endpoint defect constant `C_eps_actual` (`C_eps_actual * D ^ 15 ≤ n ^ 23`)
for the proved Phase 7.1B Lean constants (`C_ov = 9830400`, `C_bad = 108`, `C_strip = 540`,
`C_wit = 0`, `C_rare = 16`, `C_nc = 1000`, `6000000 * rich ≤ n ^ 2`). -/
abbrev C_eps_actual : ℕ := 10 * 1200000000 ^ 15

/-- Concrete endpoint budget theorem instantiated with the exact verified Lean constants
from `Phase7Filter`, `Phase7FilteredOverlap`, `TriangleLoss`, and `Phase7Dominant`.
Uses `s = ⌊n^{1/15}⌋`, `t = 3 * s ^ 7`, `L = 225 * s ^ 14`, `Δ = s ^ 8`, `J = s ^ 12`,
`M = 1200000000`, `N_actual = 300 ^ 15`, `C_eps_actual = 10 * 1200000000 ^ 15`. -/
theorem phase7_endpoint_actual {n D rich : ℕ}
    (hn : N_actual ≤ n) (hD : C_eps_actual * D ^ 15 ≤ n ^ 23)
    (hrich : 6000000 * rich ≤ n ^ 2) :
    ∃ t L Δ J : ℕ,
      3 ≤ t ∧ n ^ 7 ≤ t ^ 15 ∧ t ^ 15 ≤ 3 ^ 15 * n ^ 7 ∧
      4 ≤ J ∧ 4 * D ≤ J ^ 2 ∧
      6 * n * J ≤ L ^ 2 ∧
      (6 * n) ^ 6 * 9830400 * (Δ + 1) ≤ t ^ 6 * L ^ 4 ∧
      30000 * D ≤ n ^ 2 ∧ 60000 ≤ n ∧
      ∀ u N_nc N_rare : ℕ,
        (Δ + 1) * u ≤ 540 * t * (Δ + 1) * D + 108 * n * D + 6 * (Δ + 1) * rich →
        t ^ 2 * N_nc ^ 2 ≤ 1000 * D ^ 3 →
        t * N_rare ≤ 16 * L * D →
        50000 * (4 * (u + N_nc + N_rare) + 3 * n) ≤ n ^ 2 := by
  obtain ⟨s, hs, hlo, hhi⟩ := exists_scale15 hn
  set t := 3 * s ^ 7
  set L := 225 * s ^ 14
  set Δ := s ^ 8
  set J := s ^ 12
  set M := 1200000000
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le (by decide : 0 < 300) hs
  have hs7_pos : 0 < s ^ 7 := pow_pos hs_pos 7
  have ht_pos : 0 < t := Nat.mul_pos (by decide : 0 < 3) hs7_pos
  have hM_pos : 0 < M := by decide
  obtain ⟨h10n, hn6, _⟩ := scale15_rounding hs hhi
  have hMD : M * D ≤ s ^ 23 := defect_scale15 hs hhi hD
  have hs15_ge : 300 ^ 15 ≤ s ^ 15 := Nat.pow_le_pow_left hs 15
  have hn_ge_1125000 : 1125000 ≤ n :=
    (by norm_num : 1125000 ≤ 300 ^ 15).trans (hs15_ge.trans hlo)
  have ht3 : 3 ≤ t := by
    have h1 : 1 ≤ s ^ 7 := Nat.one_le_pow 7 s hs_pos
    calc
      3 = 3 * 1 := by ring
      _ ≤ 3 * s ^ 7 := Nat.mul_le_mul_left 3 h1
  have ht_lo : n ^ 7 ≤ t ^ 15 := by
    have hmul : 10 ^ 7 * n ^ 7 ≤ 10 ^ 7 * t ^ 15 := by
      have hc : 11 ^ 7 ≤ 10 ^ 7 * 3 ^ 15 := by norm_num
      calc
        10 ^ 7 * n ^ 7 = (10 * n) ^ 7 := by ring
        _ ≤ (11 * s ^ 15) ^ 7 := Nat.pow_le_pow_left h10n 7
        _ = 11 ^ 7 * s ^ 105 := by ring
        _ ≤ (10 ^ 7 * 3 ^ 15) * s ^ 105 := Nat.mul_le_mul_right _ hc
        _ = 10 ^ 7 * t ^ 15 := by dsimp [t]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 10 ^ 7)
  have ht_hi : t ^ 15 ≤ 3 ^ 15 * n ^ 7 := by
    calc
      t ^ 15 = 3 ^ 15 * (s ^ 15) ^ 7 := by dsimp [t]; ring
      _ ≤ 3 ^ 15 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 7)
  have hJ4 : 4 ≤ J :=
    (by norm_num : 4 ≤ 300 ^ 12).trans (Nat.pow_le_pow_left hs 12)
  have hJD : 4 * D ≤ J ^ 2 := by
    calc
      4 * D ≤ M * D := Nat.mul_le_mul_right D (by decide : 4 ≤ M)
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
    have hcoeff : 6 ^ 6 * 9830400 * 2 * 2 ≤ 3 ^ 6 * 225 ^ 4 := by norm_num
    calc
      (6 * n) ^ 6 * 9830400 * (Δ + 1)
          = 6 ^ 6 * 9830400 * n ^ 6 * (Δ + 1) := by ring
      _ ≤ 6 ^ 6 * 9830400 * (2 * s ^ 90) * (2 * s ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hn6) hD1
      _ = (6 ^ 6 * 9830400 * 2 * 2) * s ^ 98 := by ring
      _ ≤ (3 ^ 6 * 225 ^ 4) * s ^ 98 := Nat.mul_le_mul_right _ hcoeff
      _ = t ^ 6 * L ^ 4 := by dsimp [t, L]; ring
  have hrecD : 30000 * D ≤ n ^ 2 := by
    have hs23_30 : s ^ 23 ≤ s ^ 30 := Nat.pow_le_pow_right hs_pos (by decide : 23 ≤ 30)
    calc
      30000 * D ≤ M * D := Nat.mul_le_mul_right D (by decide : 30000 ≤ M)
      _ ≤ s ^ 23 := hMD
      _ ≤ s ^ 30 := hs23_30
      _ = (s ^ 15) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hlo 2
  have hrecN : 60000 ≤ n := (by decide : 60000 ≤ 1125000).trans hn_ge_1125000
  refine ⟨t, L, Δ, J, ht3, ht_lo, ht_hi, hJ4, hJD, hjoin, hlatt, hrecD, hrecN, ?_⟩
  intro u N_nc N_rare hu hnc hrare
  -- Bound 3000000 * u ≤ 9 * n ^ 2 (weights: 5 strip + 1 bad + 3 rich)
  have hu_b : 3000000 * u ≤ 9 * n ^ 2 := by
    have hstrip_part : 3000000 * (540 * t * (Δ + 1) * D) ≤ 5 * (Δ + 1) * n ^ 2 := by
      have hmul : M * (3000000 * (540 * t * (Δ + 1) * D)) ≤ M * (5 * (Δ + 1) * n ^ 2) := by
        have hc : 3000000 * 540 * 3 ≤ 5 * M := by norm_num
        calc
          M * (3000000 * (540 * t * (Δ + 1) * D))
              = (3000000 * 540 * 3) * (M * D) * ((Δ + 1) * s ^ 7) := by dsimp [t]; ring
          _ ≤ (5 * M) * s ^ 23 * ((Δ + 1) * s ^ 7) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hMD)
          _ = M * (5 * (Δ + 1) * (s ^ 15) ^ 2) := by ring
          _ ≤ M * (5 * (Δ + 1) * n ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2))
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    have hbad_part : 3000000 * (108 * n * D) ≤ 1 * (Δ + 1) * n ^ 2 := by
      have hmul : M * (3000000 * (108 * n * D)) ≤ M * (1 * (Δ + 1) * n ^ 2) := by
        have hc : 3000000 * 108 ≤ M := by norm_num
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
      have hc : 3000000 ^ 2 * 1000 ≤ 3 ^ 2 * M ^ 3 * s ^ 5 := by
        have h1 : 3000000 ^ 2 * 1000 ≤ 3 ^ 2 * M ^ 3 * 300 ^ 5 := by norm_num
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 5))
      calc
        t ^ 2 * M ^ 3 * (3000000 * N_nc) ^ 2
            = 3000000 ^ 2 * M ^ 3 * (t ^ 2 * N_nc ^ 2) := by ring
        _ ≤ 3000000 ^ 2 * M ^ 3 * (1000 * D ^ 3) := Nat.mul_le_mul_left _ hnc
        _ = (3000000 ^ 2 * 1000) * (M * D) ^ 3 := by ring
        _ ≤ (3 ^ 2 * M ^ 3 * s ^ 5) * (s ^ 23) ^ 3 :=
              Nat.mul_le_mul hc (Nat.pow_le_pow_left hMD 3)
        _ = t ^ 2 * M ^ 3 * ((s ^ 15) ^ 2) ^ 2 := by dsimp [t]; ring
        _ ≤ t ^ 2 * M ^ 3 * (n ^ 2) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hlo 2) 2)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos ht_pos 2) (pow_pos hM_pos 3))
  -- Bound 3000000 * N_rare ≤ 3 * n ^ 2
  have hrare_b : 3000000 * N_rare ≤ 3 * n ^ 2 := by
    have hmul : t * M * (3000000 * N_rare) ≤ t * M * (3 * n ^ 2) := by
      have hc : 3000000 * 16 * 225 ≤ 3 * 3 * M := by norm_num
      calc
        t * M * (3000000 * N_rare)
            = 3000000 * M * (t * N_rare) := by ring
        _ ≤ 3000000 * M * (16 * L * D) := Nat.mul_le_mul_left _ hrare
        _ = (3000000 * 16 * 225) * (M * D) * s ^ 14 := by dsimp [L]; ring
        _ ≤ (3 * 3 * M) * s ^ 23 * s ^ 14 :=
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

#print axioms overlap_zero_excess
#print axioms exists_scale15
#print axioms scale15_rounding
#print axioms defect_scale15
#print axioms budget_combine
#print axioms phase7_finite_budget
#print axioms phase7_endpoint_budget
#print axioms phase7_endpoint_actual

end Orchard.Grid
