import Orchard.CrossLedger
import Orchard.CrossNet

/-!
# A uniform bound from the reciprocal price of each strip

Each ordered pair earns a fixed amount at a pivot avoiding high lines.
In addition it transfers the difference of the two depth scores. Holes
forced by defective lines do not use the whole strip allowance.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns
open OrchardPlane (Form)
open Orchard.Dual (Spans)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {a : Quote} (c : ArrangementRuns S)

theorem reverse_price (hs : Spans S) (hn : 2 ≤ S.card) (hw : c.Witnessed)
    (ha : a.Checks) (hl : maxLine S ≤ a.sides)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a.population) :
    8 * (((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ)-1)*a.price)) +
      ((a.allowance:ℤ) - 8*((a.price:ℤ)+a.cap)) * (2*(defects S:ℤ)) ≤
      a.allowance * total c.system.pivots Pivot.charge := by
  apply c.reverse_bill (fun p q => c.entry a p q) (fun p q => a.score (c.height p q))
  · intro p hp q hq
    unfold entry
    split_ifs <;> omega
  · intro p hp
    exact c.account_at ha hp fun _ hd => c.entry_bound hs hn hw ha hl hb hp hd

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.reverse_price
