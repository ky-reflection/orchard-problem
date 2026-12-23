import research.translation.GridOverlap
import research.translation.Phase7FilteredCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Filtered Pencil Overlap Bounds (Phase 7.1B, Section 3.3)

Extends `Pencil.product_overlap` and `Pencil.with_join` from unit-density covers
(`A.card * t ≤ X.card`) to scaled covers (`A.card * t ≤ C * X.card`), incurring
a factor `C ^ 8`. Specializing to `C = 2` via `ap_goodActive` yields the
filtered overlap estimate on `goodActive S t Δ h ∩ goodActive S t Δ v` with
explicit constant `2 ^ 8 * 38400 = 9830400`, together with both a real-valued
corollary (`15 = ⌈9830400^(1/6)⌉`) and a division-free `ℕ` separation bridge
into `Orchard.Grid.no_excess` / `dominant_pencil_contradiction`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (det lift)
open ProjectiveCubic (Normal det_flip)

variable {S U X Y : Finset Point} {K Δ t J C : ℕ} {A B : Finset ℕ} {h v : Rechart}
variable {O P : Homogeneous}

/-- Scaled product overlap for covers satisfying `A.card * t ≤ C * X.card` and
`B.card * t ≤ C * Y.card`. Reduces to `Pencil.product_overlap` when `C = 1`. -/
theorem product_overlap_scaled (ht : 0 < t)
    (r : APcover h (4 * t + 1) A X) (c : APcover v (4 * t + 1) B Y)
    (a : A.card * t ≤ C * X.card) (b : B.card * t ≤ C * Y.card)
    (sx : U ⊆ X) (sy : U ⊆ Y) (sub : U ⊆ S)
    (low : ∀ p ∈ U, defectDegree S p ≤ Δ)
    (away : ∀ p ∈ U, det h.infinity v.infinity (lift p) ≠ 0) :
    (U.card * t) ^ 6 ≤ 38400 * C ^ 8 * (X.card * Y.card) ^ 4 * (Δ + 1) := by
  have e := (APmono r sx).defect_overlap (APmono c sy) sub low away
  have u := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul a b) 4)
    (Nat.pow_le_pow_left (show 4 * t + 1 ≤ 5 * t by omega) 2)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
  calc
    (U.card * t) ^ 6 * t ^ 2
        = U.card ^ 6 * t ^ 8 := by ring
    _ ≤ (A.card * B.card) ^ 4 * (1536 * (4 * t + 1) ^ 2 * (Δ + 1)) * t ^ 8 :=
          Nat.mul_le_mul_right _ e
    _ = 1536 * ((A.card * t * (B.card * t)) ^ 4 * (4 * t + 1) ^ 2) * (Δ + 1) := by ring
    _ ≤ 1536 * ((C * X.card * (C * Y.card)) ^ 4 * (5 * t) ^ 2) * (Δ + 1) :=
          Nat.mul_le_mul_right (Δ + 1) (Nat.mul_le_mul_left 1536 u)
    _ = 38400 * C ^ 8 * (X.card * Y.card) ^ 4 * (Δ + 1) * t ^ 2 := by ring

/-- Scaled join-subtracted overlap bound for two distinct pencil centres. -/
theorem with_join_scaled (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4 * defects S ≤ J ^ 2)
    (r : APcover h (4 * t + 1) A X) (c : APcover v (4 * t + 1) B Y)
    (a : A.card * t ≤ C * X.card) (b : B.card * t ≤ C * Y.card)
    (sx : U ⊆ X) (sy : U ⊆ Y) (sub : U ⊆ S)
    (low : ∀ x ∈ U, defectDegree S x ≤ Δ) :
    ((U.card - J) * t) ^ 6 ≤ 38400 * C ^ 8 * (X.card * Y.card) ^ 4 * (Δ + 1) := by
  let V := U \ joinSet S O P
  have s : V ⊆ U := sdiff_subset
  have away (x) (hx : x ∈ V) : det h.infinity v.infinity (lift x) ≠ 0 := by
    obtain ⟨i, ni, ei⟩ := ph.scale
    obtain ⟨j, nj, ej⟩ := pv.scale
    have k : det O P (lift x) ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub (s hx), e⟩)
    rw [ei, ej, ProjectiveCubic.det_scale_left, det_flip O, ProjectiveCubic.det_scale_left,
      det_flip P O]
    exact mul_ne_zero ni (neg_ne_zero.mpr (mul_ne_zero nj (neg_ne_zero.mpr k)))
  have l : U.card - J ≤ V.card := by
    have eq : V.card + (U ∩ joinSet S O P).card = U.card :=
      card_sdiff_add_card_inter U _
    have le : (U ∩ joinSet S O P).card ≤ J :=
      (card_le_card inter_subset_right).trans (join_bound o p ne hj hd)
    omega
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right t l) 6).trans
    (product_overlap_scaled ht r c a b (s.trans sx) (s.trans sy) (s.trans sub)
      (fun x hx => low x (s hx)) away)

/-- Overlap bound for any common subset `U` of two filtered active sets.
No separate low-defect hypothesis on `U` is needed because every element of
`goodActive S t Δ h` already has `defectDegree S x ≤ Δ`. -/
theorem goodActive_overlap_subset (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4 * defects S ≤ J ^ 2)
    (sx : U ⊆ goodActive S t Δ h) (sy : U ⊆ goodActive S t Δ v) :
    ((U.card - J) * t) ^ 6 ≤
      9830400 * ((goodActive S t Δ h).card * (goodActive S t Δ v).card) ^ 4 * (Δ + 1) := by
  obtain ⟨m, a, r⟩ := ap_goodActive ht Δ h S
  obtain ⟨l, b, c⟩ := ap_goodActive ht Δ v S
  have hw := with_join_scaled (C := 2) ht o p ne ph pv hj hd r c
    (by rwa [card_range]) (by rwa [card_range]) sx sy
    (sx.trans (goodActive_subset S t Δ h))
    (fun x hx => goodActive_low_defect (sx hx))
  simpa only [show 38400 * 2 ^ 8 = 9830400 by decide] using hw

/-- Filtered overlap bound directly on `goodActive S t Δ h ∩ goodActive S t Δ v`. -/
theorem goodActive_overlap (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4 * defects S ≤ J ^ 2) :
    (((goodActive S t Δ h ∩ goodActive S t Δ v).card - J) * t) ^ 6 ≤
      9830400 * ((goodActive S t Δ h).card * (goodActive S t Δ v).card) ^ 4 * (Δ + 1) :=
  goodActive_overlap_subset ht o p ne ph pv hj hd inter_subset_left inter_subset_right

/-- Division-free `ℕ` bridge from `goodActive_overlap` into the pairwise separation
condition `3 * S.card * |F_O ∩ F_P| ≤ |F_O| * |F_P|` required by
`Orchard.Grid.no_excess` and `dominant_pencil_contradiction`. -/
theorem goodActive_sep (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4 * defects S ≤ J ^ 2)
    (h1 : 6 * S.card * J ≤ (goodActive S t Δ h).card * (goodActive S t Δ v).card)
    (h2 : (6 * S.card) ^ 6 * 9830400 * (Δ + 1) ≤
      ((goodActive S t Δ h).card * (goodActive S t Δ v).card) ^ 2 * t ^ 6) :
    3 * S.card * (goodActive S t Δ h ∩ goodActive S t Δ v).card ≤
      (goodActive S t Δ h).card * (goodActive S t Δ v).card := by
  set a := (goodActive S t Δ h ∩ goodActive S t Δ v).card
  set M := (goodActive S t Δ h).card * (goodActive S t Δ v).card
  have ho : ((a - J) * t) ^ 6 ≤ 9830400 * M ^ 4 * (Δ + 1) :=
    goodActive_overlap ht o p ne ph pv hj hd
  have hpow : (6 * S.card * (a - J) * t) ^ 6 ≤ (M * t) ^ 6 := by
    calc
      (6 * S.card * (a - J) * t) ^ 6
          = (6 * S.card) ^ 6 * ((a - J) * t) ^ 6 := by ring
      _ ≤ (6 * S.card) ^ 6 * (9830400 * M ^ 4 * (Δ + 1)) := Nat.mul_le_mul_left _ ho
      _ = ((6 * S.card) ^ 6 * 9830400 * (Δ + 1)) * M ^ 4 := by ring
      _ ≤ (M ^ 2 * t ^ 6) * M ^ 4 := Nat.mul_le_mul_right _ h2
      _ = (M * t) ^ 6 := by ring
  have hmul : 6 * S.card * (a - J) * t ≤ M * t :=
    (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp hpow
  have hsub : 6 * S.card * (a - J) ≤ M := Nat.le_of_mul_le_mul_right hmul ht
  have hadd : 6 * S.card * a ≤ 6 * S.card * (a - J) + 6 * S.card * J := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (6 * S.card) (by omega)
  have h2a : 2 * (3 * S.card * a) = 6 * S.card * a := by ring
  omega

/-- Real-valued corollary of `goodActive_overlap` with explicit constant
`15` (`9830400 ≤ 15 ^ 6 = 11390625`). -/
theorem goodActive_overlap_real (ht : 0 < t) (o : Normal O) (p : Normal P) (ne : O ≠ P)
    (ph : Pole S O h) (pv : Pole S P v) (hj : 4 ≤ J) (hd : 4 * defects S ≤ J ^ 2) :
    ((goodActive S t Δ h ∩ goodActive S t Δ v).card : ℝ) ≤
      (J : ℝ) +
        15 * (((goodActive S t Δ h).card : ℝ) * ((goodActive S t Δ v).card : ℝ)) ^ ((2 : ℝ) / 3) *
          ((Δ : ℝ) + 1) ^ ((1 : ℝ) / 6) / (t : ℝ) := by
  set U := goodActive S t Δ h ∩ goodActive S t Δ v
  set X := goodActive S t Δ h
  set Y := goodActive S t Δ v
  set rhs : ℝ :=
    15 * ((X.card : ℝ) * (Y.card : ℝ)) ^ ((2 : ℝ) / 3) * ((Δ : ℝ) + 1) ^ ((1 : ℝ) / 6) / (t : ℝ)
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hrhs : 0 ≤ rhs := by unfold rhs; positivity
  by_cases hJ : U.card ≤ J
  · have hJ' : (U.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  · have hle : J ≤ U.card := by omega
    have hnat : (((U.card - J) * t) ^ 6 : ℕ) ≤ 9830400 * (X.card * Y.card) ^ 4 * (Δ + 1) :=
      goodActive_overlap ht o p ne ph pv hj hd
    have hreal : (((U.card : ℝ) - (J : ℝ)) * (t : ℝ)) ^ 6 ≤
        9830400 * ((X.card : ℝ) * (Y.card : ℝ)) ^ 4 * ((Δ : ℝ) + 1) := by
      have h0 : ((((U.card - J) * t) ^ 6 : ℕ) : ℝ) ≤
          ((9830400 * (X.card * Y.card) ^ 4 * (Δ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hle] at h0
      push_cast at h0
      exact h0
    have hxy : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
    have hΔ : 0 ≤ (Δ : ℝ) + 1 := by positivity
    have hpow_xy : (((X.card : ℝ) * (Y.card : ℝ)) ^ ((2 : ℝ) / 3)) ^ (6 : ℕ) =
        ((X.card : ℝ) * (Y.card : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxy]
      norm_num
    have hpow_Δ : (((Δ : ℝ) + 1) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (Δ : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ]
      norm_num
    have hrt : rhs * (t : ℝ) =
        15 * ((X.card : ℝ) * (Y.card : ℝ)) ^ ((2 : ℝ) / 3) * ((Δ : ℝ) + 1) ^ ((1 : ℝ) / 6) :=
      div_mul_cancel₀ _ ht'.ne'
    have hpow_rhs : (rhs * (t : ℝ)) ^ (6 : ℕ) =
        11390625 * ((X.card : ℝ) * (Y.card : ℝ)) ^ 4 * ((Δ : ℝ) + 1) := by
      rw [hrt, mul_pow, mul_pow, hpow_xy, hpow_Δ]
      norm_num
    have h6 : (((U.card : ℝ) - (J : ℝ)) * (t : ℝ)) ^ (6 : ℕ) ≤ (rhs * (t : ℝ)) ^ (6 : ℕ) := by
      rw [hpow_rhs]
      have hprod : 0 ≤ ((X.card : ℝ) * (Y.card : ℝ)) ^ 4 * ((Δ : ℝ) + 1) := by positivity
      nlinarith
    have hlin : ((U.card : ℝ) - (J : ℝ)) * (t : ℝ) ≤ rhs * (t : ℝ) :=
      le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (mul_nonneg hrhs ht'.le) h6
    have hsub : (U.card : ℝ) - (J : ℝ) ≤ rhs := le_of_mul_le_mul_right hlin ht'
    linarith

#print axioms product_overlap_scaled
#print axioms with_join_scaled
#print axioms goodActive_overlap_subset
#print axioms goodActive_overlap
#print axioms goodActive_sep
#print axioms goodActive_overlap_real

end Orchard.RealRows.TheoremC.Pencil
