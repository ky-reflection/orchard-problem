import Orchard.OutsidePrice

/-!
# A lower endpoint test for the number of points on a cubic

For a proposed population A the identity
a k - A(n-A) = (a-A)(k-A) gives the test without evaluating
a quadratic at a nonintegral endpoint. On the narrow residual
range the charge is rounded separately at each exterior point.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {n a k m C A J : ℤ} {S : Finset Point} {F : Form ℝ}

theorem population_test (he : a + k = n) (hk : A ≤ k) (hm : 0 ≤ m) (hk₀ : 0 ≤ k)
    (h : ((8*a+8)/9)*k + m*a + J ≤ C*n)
    (ht : 9*C*n < 8*A*(n-A) + 9*m*A + 9*J) : a < A := by
  by_contra! ha
  have h₁ := Int.mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hk)
  have h₂ := Int.mul_le_mul_of_nonneg_right (show 8*a ≤ 9*((8*a+8)/9) by omega) hk₀
  have h₃ := Int.mul_le_mul_of_nonneg_left ha hm
  subst n
  linarith only [ht,h,h₁,h₂,h₃]

theorem System.population_limit (c : System S) (hv : Violates S) (hn : 120 ≤ S.card)
    (hf : F.full) (hl : F.noLine) (hm : 0 ≤ m) (hC : m ≤ C)
    (hg : ∀ p ∈ S, p ∉ highPoints S → m ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge + J ≤ C * ((S.card : ℤ) - (highPoints S).card))
    (hA : 6*A ≤ (S.card : ℤ) + 1)
    (ht : 9*C*(S.card : ℤ) < 8*A*((S.card : ℤ)-A) + 9*m*A + 9*J) :
    ((zeroSet S F).card : ℤ) < A := by
  have he := zero_add_off S F
  have hk := quarter_complement hv hn hf hl
  have h := c.rounded_price hf hl hm hC hg hb
  exact population_test (by omega) (by omega) hm (by omega) h ht

theorem System.population96 (c : System S) (hv : Violates S) (hn : 1147 ≤ S.card)
    (hf : F.full) (hl : F.noLine) (hm : 88 ≤ m) (hC : m ≤ 96)
    (hg : ∀ p ∈ S, p ∉ highPoints S → m ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge + 672 ≤ 96 * ((S.card : ℤ) - (highPoints S).card)) :
    (zeroSet S F).card ≤ 108 ∧ (90 ≤ m → (zeroSet S F).card ≤ 106) := by
  have ha := c.population_limit (A := 109) hv (by omega) hf hl (by omega) hC hg hb
    (by omega) (by omega)
  refine ⟨by omega,fun hr => ?_⟩
  by_contra! hh
  have hu := c.rounded_price hf hl (by omega : (0 : ℤ) ≤ 90) (by decide)
    (fun p hp he => hr.trans (hg p hp he)) hb
  rw [show (8 * ((zeroSet S F).card : ℤ) + 8)/9 = 96 by omega] at hu
  have := zero_add_off S F
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.population_test
#print axioms Orchard.RealRows.System.population_limit
#print axioms Orchard.RealRows.System.population96
