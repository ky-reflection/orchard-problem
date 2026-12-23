import research.translation.SweepMovement

/-!
# Parameterized 9-DOF Sweep Incidence Inequalities (Phase 7.2A)

Combines `SweepMovement.exists_paramSweep` and `SweepBlocks.ParamSchedule.blocks_incidence`
for free band width `h ≥ 1`, free block length `g ≥ 1`, and an abstract 9-DOF local
block bound `hloc`:
- `sweep_incidence_param`: direct block-count incidence bound.
- `sweep_incidence_mul`: division-free master inequality in `ℕ`.
- `sweep_incidence_balanced`: specialization at `h = max C_loc 1 * g ^ 9`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

private theorem mul_div_le_div_mul (c a : ℕ) {h : ℕ} (hh : 0 < h) :
    c * (a / h) ≤ c * a / h := by
  rw [Nat.le_div_iff_mul_le hh]
  calc
    c * (a / h) * h = c * (a / h * h) := by ring
    _ ≤ c * a := Nat.mul_le_mul_left c (Nat.div_mul_le_self a h)

/-- Parameterized sweep incidence inequality for free band width `h ≥ 1`,
free block length `g ≥ 1`, and abstract 9-DOF local bound `hloc`. -/
theorem sweep_incidence_param {S : Finset Point} {F : Finset (Finset Point)} {h g C_loc : ℕ}
    (hs : ∀ X ∈ F, Support S X) (hh : 1 ≤ h) (hg : 1 ≤ g)
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    ∑ X ∈ F, X.card ≤
      9 * (((2 * S.card + (∑ X ∈ F, X.card) / h) / g + 1) * (3 * h) +
        (6 * F.card + 1188 * F.card ^ 2 / h)) +
      ((2 * S.card + (∑ X ∈ F, X.card) / h) / g + 1) * C_loc * g ^ 9 := by
  obtain ⟨T_ev, hTev, ⟨w⟩⟩ := exists_paramSweep S F hs hh
  have hinc := w.schedule.blocks_incidence hg hloc
  have hK : T_ev / g + 1 ≤ (2 * S.card + (∑ X ∈ F, X.card) / h) / g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right hTev) 1
  have hM : 2 * (3 * F.card + 594 * F.card ^ 2 / h) ≤ 6 * F.card + 1188 * F.card ^ 2 / h := by
    calc
      2 * (3 * F.card + 594 * F.card ^ 2 / h)
          = 6 * F.card + 2 * (594 * F.card ^ 2 / h) := by ring
      _ ≤ 6 * F.card + 2 * (594 * F.card ^ 2) / h :=
          Nat.add_le_add_left (mul_div_le_div_mul 2 (594 * F.card ^ 2) (by omega)) _
      _ = 6 * F.card + 1188 * F.card ^ 2 / h := by
          rw [show 2 * (594 * F.card ^ 2) = 1188 * F.card ^ 2 by ring]
  refine hinc.trans (Nat.add_le_add ?_ ?_)
  · exact Nat.mul_le_mul_left 9 (Nat.add_le_add (Nat.mul_le_mul_right (3 * h) hK) hM)
  · exact Nat.mul_le_mul_right (g ^ 9) (Nat.mul_le_mul_right C_loc hK)

/-- Division-free master sweep incidence inequality in `ℕ`, valid for all
`h ≥ 1`, `g ≥ 1`, and any local 9-DOF block bound `hloc`. -/
theorem sweep_incidence_mul {S : Finset Point} {F : Finset (Finset Point)} {h g C_loc : ℕ}
    (hs : ∀ X ∈ F, Support S X) (hh : 1 ≤ h) (hg : 1 ≤ g)
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    g * h * (∑ X ∈ F, X.card) ≤
      (27 * h + C_loc * g ^ 9) * (2 * S.card * h + (∑ X ∈ F, X.card) + g * h) +
      54 * g * h * F.card + 10692 * g * F.card ^ 2 := by
  let I := ∑ X ∈ F, X.card
  let T := 2 * S.card + I / h
  let K := T / g + 1
  have h0 : I ≤ 9 * (K * (3 * h) + (6 * F.card + 1188 * F.card ^ 2 / h)) + K * C_loc * g ^ 9 :=
    sweep_incidence_param hs hh hg hloc
  have hKg : K * g ≤ T + g := by
    calc
      K * g = T / g * g + g := by dsimp [K]; ring
      _ ≤ T + g := Nat.add_le_add_right (Nat.div_mul_le_self T g) g
  have hKgh : K * g * h ≤ 2 * S.card * h + I + g * h := by
    calc
      K * g * h ≤ (T + g) * h := Nat.mul_le_mul_right h hKg
      _ = 2 * S.card * h + I / h * h + g * h := by dsimp [T]; ring
      _ ≤ 2 * S.card * h + I + g * h :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_mul_le_self I h) _) _
  have hM2 : 1188 * F.card ^ 2 / h * h ≤ 1188 * F.card ^ 2 :=
    Nat.div_mul_le_self (1188 * F.card ^ 2) h
  calc
    g * h * I
        ≤ g * h * (9 * (K * (3 * h) + (6 * F.card + 1188 * F.card ^ 2 / h)) +
            K * C_loc * g ^ 9) := Nat.mul_le_mul_left (g * h) h0
    _ = (27 * h + C_loc * g ^ 9) * (K * g * h) + 54 * g * h * F.card +
          9 * g * (1188 * F.card ^ 2 / h * h) := by ring
    _ ≤ (27 * h + C_loc * g ^ 9) * (2 * S.card * h + I + g * h) + 54 * g * h * F.card +
          9 * g * (1188 * F.card ^ 2) :=
        Nat.add_le_add
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hKgh) _)
          (Nat.mul_le_mul_left (9 * g) hM2)
    _ = (27 * h + C_loc * g ^ 9) * (2 * S.card * h + I + g * h) +
          54 * g * h * F.card + 10692 * g * F.card ^ 2 := by ring

/-- Balanced 9-DOF sweep incidence inequality obtained by setting
`A = max C_loc 1` and `h = A * g ^ 9` and cancelling `g > 0`. -/
theorem sweep_incidence_balanced {S : Finset Point} {F : Finset (Finset Point)} {g C_loc : ℕ}
    (hs : ∀ X ∈ F, Support S X) (hg : 1 ≤ g)
    (hloc : ∀ V ⊆ F, ∀ B : Finset Point,
      ∑ X ∈ V, (X ∩ B).card ≤ 9 * V.card + C_loc * B.card ^ 9) :
    max C_loc 1 * g ^ 9 * (∑ X ∈ F, X.card) ≤
      56 * max C_loc 1 ^ 2 * S.card * g ^ 17 +
      28 * max C_loc 1 * g ^ 8 * (∑ X ∈ F, X.card) +
      28 * max C_loc 1 ^ 2 * g ^ 18 +
      54 * max C_loc 1 * g ^ 9 * F.card +
      10692 * F.card ^ 2 := by
  let A := max C_loc 1
  let h := A * g ^ 9
  let I := ∑ X ∈ F, X.card
  have hA1 : 1 ≤ A := le_max_right C_loc 1
  have hCA : C_loc ≤ A := le_max_left C_loc 1
  have hg_pos : 0 < g := by omega
  have hh : 1 ≤ h := Nat.mul_pos hA1 (pow_pos hg_pos 9)
  have hmul := sweep_incidence_mul hs hh hg hloc
  have hcoef : 27 * h + C_loc * g ^ 9 ≤ 28 * A * g ^ 9 := by
    calc
      27 * h + C_loc * g ^ 9 = 27 * (A * g ^ 9) + C_loc * g ^ 9 := rfl
      _ ≤ 27 * (A * g ^ 9) + A * g ^ 9 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (g ^ 9) hCA) _
      _ = 28 * A * g ^ 9 := by ring
  have hstep : g * (A * g ^ 9 * I) ≤
      g * (56 * A ^ 2 * S.card * g ^ 17 + 28 * A * g ^ 8 * I +
        28 * A ^ 2 * g ^ 18 + 54 * A * g ^ 9 * F.card + 10692 * F.card ^ 2) := by
    calc
      g * (A * g ^ 9 * I) = g * h * I := by dsimp [h]; ring
      _ ≤ (27 * h + C_loc * g ^ 9) * (2 * S.card * h + I + g * h) +
            54 * g * h * F.card + 10692 * g * F.card ^ 2 := hmul
      _ ≤ (28 * A * g ^ 9) * (2 * S.card * (A * g ^ 9) + I + g * (A * g ^ 9)) +
            54 * g * (A * g ^ 9) * F.card + 10692 * g * F.card ^ 2 := by
          refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
          exact Nat.mul_le_mul_right _ hcoef
      _ = g * (56 * A ^ 2 * S.card * g ^ 17 + 28 * A * g ^ 8 * I +
            28 * A ^ 2 * g ^ 18 + 54 * A * g ^ 9 * F.card + 10692 * F.card ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hstep hg_pos

#print axioms sweep_incidence_param
#print axioms sweep_incidence_mul
#print axioms sweep_incidence_balanced

end Orchard.RealRows.TheoremC
