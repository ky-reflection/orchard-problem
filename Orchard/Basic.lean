import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Defs

/-!
# Real affine lines and the orchard statistic

Lines are sets of points. Taking the image of all ordered distinct pairs
discards repetitions before we count exact intersections.
-/

noncomputable section
open scoped Classical

namespace Orchard

abbrev Point := ℝ × ℝ

/-- Vanishing of the oriented affine area. -/
def Collinear (p q r : Point) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- The two defining points must be distinct when this is used as a line. -/
def line (p q : Point) : Set Point := {r | Collinear p q r}

def IsLine (l : Set Point) : Prop := ∃ p q : Point, p ≠ q ∧ l = line p q

def lines (S : Finset Point) : Finset (Set Point) :=
  S.offDiag.image fun x => line x.1 x.2

def pointsOn (S : Finset Point) (l : Set Point) : Finset Point :=
  S.filter (· ∈ l)

def linesOfSize (S : Finset Point) (r : ℕ) : Finset (Set Point) :=
  (lines S).filter fun l => (pointsOn S l).card = r

def ordinaryLines (S : Finset Point) := linesOfSize S 2

def tripleLines (S : Finset Point) := linesOfSize S 3

def highLines (S : Finset Point) : Finset (Set Point) :=
  (lines S).filter fun l => 4 ≤ (pointsOn S l).card

def triples (S : Finset Point) : ℕ := (tripleLines S).card

/-- Use signed floor division before converting to a natural number. -/
def formula (n : ℕ) : ℕ := ((n : ℤ) * ((n : ℤ) - 3) / 6 + 1).toNat

def attainable (n : ℕ) : Set ℕ :=
  {t | ∃ S : Finset Point, S.card = n ∧ triples S = t}

def Upper (n : ℕ) : Prop := ∀ S : Finset Point, S.card = n → triples S ≤ formula n

def Lower (n : ℕ) : Prop := formula n ∈ attainable n

def Maximum (n : ℕ) : Prop := IsGreatest (attainable n) (formula n)

theorem maximum_iff (n : ℕ) : Maximum n ↔ Lower n ∧ Upper n := by
  constructor
  · rintro ⟨h, hmax⟩
    exact ⟨h, fun S hs => hmax ⟨S, hs, rfl⟩⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, ?_⟩
    rintro _ ⟨S, hs, rfl⟩
    exact hu S hs

end Orchard
