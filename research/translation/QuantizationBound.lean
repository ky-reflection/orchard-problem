import research.translation.QuantizedEdits
import Mathlib.Algebra.Order.Round
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

def Cap (S : Finset Point) (H : Finset Homogeneous) (k : ℕ) :=
  ∀ p ∈ S \ retained S H, (incidentLines (retained S H) p 3).card ≤ k

theorem loss_side (p : Parent H) (cap : Cap S H k) :
    2*defects S ≤ (cost S H + 2)*S.card + 6*outside S H*k := by
  have h := lost_le (retained_subset S H) cap
  have c := outside_count S H
  have a := card_sdiff_add_card_eq_card (retained_subset S H)
  have e : (S \ retained S H).card = outside S H := by unfold outside; omega
  rw [e] at h
  obtain ⟨C,o,B,_,cl,rfl⟩ := p
  have r := retained_identity S o B cl
  dsimp only at r
  rw [mul_assoc 6]
  omega

private theorem upper_arith {a r e n d : ℤ} (h : n = a+e) (u : 0 ≤ r) (v : 0 ≤ e)
    (p : r*(a-r-12) + 2*e*(a-3*r-e-18) ≤ 2*(d-n+3)) :
    (r+2*e+2)*n ≤ 2*d+20*(r+2*e+1)^2 := by
  rw [h] at p ⊢
  nlinarith only [u,v,p,mul_nonneg u v,sq_nonneg r,sq_nonneg e]

/-- This side is unconditional, even for a large number of outliers. -/
theorem gain_side (S : Finset Point) (p : Parent H) :
    (cost S H + 2)*S.card ≤ 2*defects S + 20*(cost S H+1)^2 := by
  obtain ⟨C,o,B,_,cl,rfl⟩ := p
  let _ := asGroup o (medial C)
  have h := Rigidity.penalty (group_model o (medial C) S) (smoothSet_subset _ _)
    (exterior_control o (medial C) S) cl (twice_le_four o (medial C) B)
    (flexes_le_three o (medial C) B)
  dsimp only at h
  rw [hole_count,intersection_count] at h
  have m := outside_count S (B.image Pt.rep)
  have e : (S.card : ℤ) - (retained S (B.image Pt.rep)).card =
      ((S.image lift \ B.image Pt.rep).card : ℤ) := by omega
  rw [e] at h
  unfold cost holes outside
  exact_mod_cast upper_arith (by omega) (by omega) (by omega) h

theorem discrepancy (hn : 27 ≤ S.card) (p : decodes S H) (cap : Cap S H k) :
    |2*(defects S : ℤ) - (weight S + 2 : ℤ)*S.card| ≤
      20*(weight S+1 : ℤ)^2 + 6*(outside S H : ℤ)*k := by
  rw [read_model hn p]
  have u := Int.ofNat_le.mpr (gain_side S p.1)
  have v := Int.ofNat_le.mpr (loss_side p.1 cap)
  push_cast at u v
  have w : 0 ≤ 6*(outside S H : ℤ)*k := by positivity
  have z : 0 ≤ 20*(cost S H+1 : ℤ)^2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [u,v,w,z]

def error (S : Finset Point) : ℝ :=
  2*(defects S : ℝ)/S.card - (weight S + 2 : ℝ)

theorem rounding (h : |error S| < 1/2) :
    (weight S : ℤ) = round (2*(defects S : ℝ)/S.card) - 2 := by
  have e : round (2*(defects S : ℝ)/S.card) = (weight S : ℤ)+2 := by
    rw [round_eq_iff,Set.mem_Ico]
    push_cast
    unfold error at h
    rw [abs_lt] at h
    constructor <;> linarith
  omega

theorem finite_readout (hn : 27 ≤ S.card) (p : decodes S H) (cap : Cap S H k)
    (small : 2*(20*(weight S+1)^2 + 6*outside S H*k) < S.card) :
    (weight S : ℤ) = round (2*(defects S : ℝ)/S.card) - 2 := by
  have z : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have h := discrepancy hn p cap
  have hr : |2*(defects S : ℝ) - (weight S + 2 : ℝ)*S.card| ≤
      20*(weight S+1 : ℝ)^2 + 6*(outside S H : ℝ)*k := by exact_mod_cast h
  have l : 2*(20*(weight S+1 : ℝ)^2 + 6*(outside S H : ℝ)*k) < S.card := by
    exact_mod_cast small
  apply rounding
  rw [error,div_sub' z.ne',mul_comm (S.card : ℝ),abs_div,abs_of_pos z,div_lt_iff₀ z]
  linarith only [hr,l]
#print axioms discrepancy
#print axioms finite_readout

end Spectrum

end Orchard.RealRows.TheoremC
