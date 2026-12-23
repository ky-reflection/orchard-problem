import research.translation.PCover
import research.translation.Phase7Supply

/-!
# Filtered Half-Density AP Covering (Phase 7.1B, Section 3.2)

Generalizes `Pencil.ap_local` to any local pool `U` with neighbourhood supply
parameter `s > 0`, then specializes to `s = (t + 1) / 2` on `goodActive S t Δ g`.
This yields an AP cover of `goodActive S t Δ g` by arithmetic progressions of
length `4 * t + 1` with `m * t ≤ 2 * (goodActive S t Δ g).card`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)

variable {S : Finset Point} {g : Rechart} {t Δ : ℕ}

/-- Pack inside a local pool `U` with arbitrary positive supply threshold `s > 0`.
The ambient set `S` still determines all canonical steps and `close S t g`. -/
theorem ap_local_half {U : Finset Point} {s : ℕ} (hs : 0 < s)
    (supply : ∀ x ∈ U, s ≤ (U.filter (close S t g x)).card) :
    ∃ m : ℕ, m * s ≤ U.card ∧ APcover g (4 * t + 1) (range m) U := by
  obtain ⟨A, _, k, h⟩ := pack hs U U (fun x => U.filter (close S t g x))
    (fun _ _ => filter_subset _ _) supply
  let Q := fun (i : ℕ) => if e : i < A.card then (A.equivFin.symm ⟨i, e⟩).val else (0, 0)
  let st := fun i => Rechart.step S g (Q i)
  refine ⟨A.card, k, fun i => (g.image (Q i)).1, fun i => g.Y (Q i) - (2 * t : ℝ) * st i,
    st, fun i _ => (Rechart.step_pos S g (Q i)).ne', ?_⟩
  intro x hx
  obtain ⟨q, hq, r, hr, hr'⟩ := h x hx
  obtain ⟨gx, _, a, b, i, hi, e⟩ := (mem_filter.mp hr).2
  obtain ⟨_, _, c, d, j, hj, l⟩ := (mem_filter.mp hr').2
  let m := A.equivFin ⟨q, hq⟩
  have eq : Q m.val = q := by
    unfold Q
    rw [dite_eq_left m.isLt]
    exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨q, hq⟩)
  refine ⟨m.val, mem_range.mpr m.isLt, gx, ?_, 2 * t + j - i, by omega, ?_⟩
  · dsimp only
    rw [eq]
    exact a.symm.trans c
  · dsimp only [st]
    rw [eq, Nat.cast_sub (by omega : i ≤ 2 * t + j), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← b, d] at e
    linear_combination l - e

/-- Half-density local packing wrapper: `t ≤ 2 * |N_U(x)|` yields `m * t ≤ 2 * |U|`. -/
theorem ap_local_two {U : Finset Point} (ht : 0 < t)
    (supply : ∀ x ∈ U, t ≤ 2 * (U.filter (close S t g x)).card) :
    ∃ m : ℕ, m * t ≤ 2 * U.card ∧ APcover g (4 * t + 1) (range m) U := by
  let s := (t + 1) / 2
  have hs : 0 < s := by unfold s; omega
  have hsup : ∀ x ∈ U, s ≤ (U.filter (close S t g x)).card := by
    intro x hx
    have := supply x hx
    unfold s
    omega
  obtain ⟨m, hm, hcov⟩ := ap_local_half (S := S) (t := t) (g := g) hs hsup
  refine ⟨m, ?_, hcov⟩
  have h2s : t ≤ 2 * s := by unfold s; omega
  calc
    m * t ≤ m * (2 * s) := Nat.mul_le_mul_left m h2s
    _ = 2 * (m * s) := by ring
    _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 hm

/-- Filtered AP cover of `goodActive S t Δ g` with budget factor `2`. -/
theorem ap_goodActive (ht : 0 < t) (Δ : ℕ) (g : Rechart) (S : Finset Point) :
    ∃ m : ℕ, m * t ≤ 2 * (goodActive S t Δ g).card ∧
      APcover g (4 * t + 1) (range m) (goodActive S t Δ g) :=
  ap_local_two ht fun _ hy => goodActive_neighbours_two hy

#print axioms ap_local_half
#print axioms ap_local_two
#print axioms ap_goodActive

end Orchard.RealRows.TheoremC.Pencil
