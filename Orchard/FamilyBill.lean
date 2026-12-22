import Orchard.FamilyAt
import Orchard.CrossLedger

/-!
# Combining the two orderings and the common family

The membership charge sums over actual smooth sets. Its total is
bounded by a single multiple of the number of originals.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns

open OrchardPlane (Form)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {q : Quote} {g : ℕ → ℕ → ℕ} {z D : ℕ} (c : ArrangementRuns S)

theorem family_price (hn : 41 ≤ S.card) (hw : c.Witnessed)
    (ha : FamilyQuote q g z D) (hg : ReturnBound S q g) (hl : maxLine S ≤ q.sides)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ q.population)
    (hz : 9*S.card ≤ z^2) :
    8 * (((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ)-1)*q.price)) +
      ((q.allowance:ℤ) - 8*((q.price:ℤ)+q.cap)) * (2*(defects S:ℤ)) +
      320*(q.price:ℤ)*(highPoints S).card ≤
      q.allowance * total c.system.pivots Pivot.charge + 4*(D:ℤ)*S.card := by
  have ho := ordered_cost S (fun p x => (c.entry q p x:ℤ))
    (fun p x => (q.score (c.height p x):ℤ)) q.price (by
      intro p hp x hx
      unfold entry
      split_ifs <;> omega)
  have he := extra_bound D (by omega) hz (by
    intro A hA
    obtain ⟨F,hF,rfl⟩ := mem_labels.mp hA
    exact (hb _ hF.1 hF.2.1).trans ha.close)
  have he' := Int.ofNat_le.mpr he
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at he'
  have hp (p : Point) (hp : p ∈ S) :
      8 * (∑ x ∈ S.erase p, (c.entry q p x : ℤ)) +
        ((q.allowance:ℤ) - 8*((q.price:ℤ)+q.cap)) * (defectDegree S p : ℤ) +
        (if p ∈ highPoints S then 320*(q.price:ℤ) else 0) ≤
        (q.allowance:ℤ) * (c.system.pivot p).charge + 8*(extraAt S z D p:ℤ) := by
    by_cases hh : p ∈ highPoints S
    · rw [ite_eq_left hh]
      exact le_trans (c.high_budget hn hw ha hp hh) (by omega)
    rw [ite_eq_right hh,add_zero]
    apply c.account_with ha.holes hp
    exact family_budget _ _ _ _ _ fun _ hd =>
      c.clean_budget (by omega) hw ha hg hl hb hp hh hd
  have hh := sum_le_sum hp
  have hh' : S.filter (fun p => p ∈ highPoints S) = highPoints S := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨highPoints_subset S h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,hh',sum_const,
    nsmul_eq_mul,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,sum_defectDegree,
    Nat.cast_mul,Nat.cast_ofNat,← System.total_charge] at hh
  linarith only [ho,he',hh]

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.family_price
