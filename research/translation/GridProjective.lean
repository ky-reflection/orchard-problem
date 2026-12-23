import research.translation.Phase7Grid
/-! Integer labels and collinearity in a nonsingular chart. -/
open scoped Classical
open Finset

noncomputable section

namespace Orchard.RealRows.TheoremC

open Orchard.Dual (val cross)

def gridLabel (X Y : Point → ℕ) (v : ℕ × ℕ) (p : Point) : ℤ :=
  (v.2 : ℤ) * X p - (v.1 : ℤ) * Y p

variable {U : Finset Point} {g : Rechart} {X Y : Point → ℕ}

theorem grid_collinear (good : ∀ p ∈ U, g.good p)
    (coord : ∀ p ∈ U, g.image p = ((X p : ℝ), (Y p : ℝ)))
    {v : ℕ × ℕ} (hv : 0 < v.1) {p q r : Point}
    (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
    (eq : gridLabel X Y v q = gridLabel X Y v p)
    (er : gridLabel X Y v r = gridLabel X Y v p) : r ∈ line p q := by
  rw [← Orchard.Dual.cross_zero]
  have hdet_int : ((X q : ℤ) - (X p : ℤ)) * ((Y r : ℤ) - (Y p : ℤ)) -
      ((Y q : ℤ) - (Y p : ℤ)) * ((X r : ℤ) - (X p : ℤ)) = 0 := by
    dsimp only [gridLabel] at eq er
    have hmul : (v.1 : ℤ) * (((X q : ℤ) - (X p : ℤ)) * ((Y r : ℤ) - (Y p : ℤ)) -
        ((Y q : ℤ) - (Y p : ℤ)) * ((X r : ℤ) - (X p : ℤ))) = 0 := by
      linear_combination ((X r : ℤ) - (X p : ℤ)) * eq - ((X q : ℤ) - (X p : ℤ)) * er
    have hvz : (v.1 : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hv
    exact (mul_eq_zero.mp hmul).resolve_left hvz
  have hdet_real : ((X q : ℝ) - (X p : ℝ)) * ((Y r : ℝ) - (Y p : ℝ)) -
      ((Y q : ℝ) - (Y p : ℝ)) * ((X r : ℝ) - (X p : ℝ)) = 0 := by
    simpa using congrArg (fun z : ℤ => (z : ℝ)) hdet_int
  have hval : val (g.image r) (cross (g.image p) (g.image q)) = 0 := by
    rw [Orchard.Dual.val_cross, coord p hp, coord q hq, coord r hr]
    dsimp only
    linear_combination hdet_real
  have harea := g.signed_area (good p hp) (good q hq) (good r hr)
  rw [hval, mul_zero] at harea
  have hD : g.D ≠ 0 := g.nz
  exact (mul_eq_zero.mp harea.symm).resolve_left hD

theorem grid_parallel (good : ∀ p ∈ U, g.good p)
    (coord : ∀ p ∈ U, g.image p = ((X p : ℝ), (Y p : ℝ)))
    {v w : ℕ × ℕ} (hv : 0 < v.1) {p q : Point}
    (hp : p ∈ U) (hq : q ∈ U) (ne : p ≠ q)
    (e : gridLabel X Y v p = gridLabel X Y v q)
    (f : gridLabel X Y w p = gridLabel X Y w q) :
    v.1 * w.2 = w.1 * v.2 := by
  dsimp only [gridLabel] at e f
  have hdx : (X p : ℤ) - (X q : ℤ) ≠ 0 := by
    intro h
    have hx : X p = X q := by
      have : (X p : ℤ) = (X q : ℤ) := sub_eq_zero.mp h
      exact_mod_cast this
    have hmul : (v.1 : ℤ) * ((Y p : ℤ) - (Y q : ℤ)) = 0 := by
      linear_combination (v.2 : ℤ) * h - e
    have hvz : (v.1 : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hv
    have hy : Y p = Y q := by
      have : (Y p : ℤ) = (Y q : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hvz)
      exact_mod_cast this
    apply ne
    apply g.image_inj (good p hp) (good q hq)
    rw [coord p hp, coord q hq, hx, hy]
  have hprod : ((v.1 : ℤ) * (w.2 : ℤ) - (w.1 : ℤ) * (v.2 : ℤ)) * ((X p : ℤ) - (X q : ℤ)) = 0 := by
    linear_combination (v.1 : ℤ) * f - (w.1 : ℤ) * e
  have hdiff : (v.1 : ℤ) * (w.2 : ℤ) - (w.1 : ℤ) * (v.2 : ℤ) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right hdx
  have heq : (v.1 : ℤ) * (w.2 : ℤ) = (w.1 : ℤ) * (v.2 : ℤ) := sub_eq_zero.mp hdiff
  exact_mod_cast heq

theorem grid_few {K R : ℕ} (hx : ∀ p ∈ U, X p < K) (hy : ∀ p ∈ U, Y p < K)
    {v : ℕ × ℕ} (a : v.1 ≤ R) (b : v.2 ≤ R) :
    (U.image (gridLabel X Y v)).card ≤ 2 * K * R + 1 := by
  have hsub : U.image (gridLabel X Y v) ⊆ Finset.Icc (-((K * R : ℕ) : ℤ)) ((K * R : ℕ) : ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [Finset.mem_Icc]
    have h1 : v.2 * X p ≤ K * R := by
      calc v.2 * X p = X p * v.2 := Nat.mul_comm _ _
        _ ≤ K * R := Nat.mul_le_mul (hx p hp).le b
    have h2 : v.1 * Y p ≤ K * R := by
      calc v.1 * Y p = Y p * v.1 := Nat.mul_comm _ _
        _ ≤ K * R := Nat.mul_le_mul (hy p hp).le a
    have h1z : (v.2 : ℤ) * (X p : ℤ) ≤ ((K * R : ℕ) : ℤ) := by exact_mod_cast h1
    have h2z : (v.1 : ℤ) * (Y p : ℤ) ≤ ((K * R : ℕ) : ℤ) := by exact_mod_cast h2
    have h1nn : (0 : ℤ) ≤ (v.2 : ℤ) * (X p : ℤ) := by exact_mod_cast Nat.zero_le (v.2 * X p)
    have h2nn : (0 : ℤ) ≤ (v.1 : ℤ) * (Y p : ℤ) := by exact_mod_cast Nat.zero_le (v.1 * Y p)
    dsimp only [gridLabel]
    constructor <;> omega
  have hcard : (Finset.Icc (-((K * R : ℕ) : ℤ)) ((K * R : ℕ) : ℤ)).card = 2 * (K * R) + 1 := by
    rw [Int.card_Icc]
    generalize K * R = M
    omega
  calc (U.image (gridLabel X Y v)).card
      ≤ (Finset.Icc (-((K * R : ℕ) : ℤ)) ((K * R : ℕ) : ℤ)).card := Finset.card_le_card hsub
    _ = 2 * (K * R) + 1 := hcard
    _ = 2 * K * R + 1 := by rw [Nat.mul_assoc]

#print axioms grid_collinear
#print axioms grid_parallel
#print axioms grid_few
end Orchard.RealRows.TheoremC

end
