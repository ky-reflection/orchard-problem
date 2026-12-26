import research.phase86.Geometry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-! Finite labelled lines of the integer hexagonal lattice. -/
open Finset
namespace OrchardAudit86.Hole

abbrev Pt := ℤ × ℤ

def inBox (R : ℕ) (p : Pt) : Prop := inside R p.1 p.2 (-p.1-p.2)

inductive Dir where
| x | y | z | xy | yz | zx
deriving DecidableEq, Inhabited

def axes : Finset Dir := {.x, .y, .z, .xy, .yz, .zx}

def coord (i : Dir) (p : Pt) : ℤ :=
  match i with
  | .x => p.1
  | .y => p.2
  | .z => -p.1-p.2
  | .xy => p.1-p.2
  | .yz => p.1+2*p.2
  | .zx => -2*p.1-p.2

abbrev Line := Dir × ℤ
def through (i : Dir) (p : Pt) : Line := (i, coord i p)

theorem mem_axes (i : Dir) : i ∈ axes := by cases i <;> simp [axes]

theorem axes_count : axes.card = 6 := by decide

set_option maxHeartbeats 1200000 in
theorem intersection {i j : Dir} (hne : i ≠ j) {p q : Pt}
    (hi : coord i p = coord i q) (hj : coord j p = coord j q) : p = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases i <;> cases j <;> simp [coord] at * <;> constructor <;> omega

def incidences (E : Finset Pt) := axes ×ˢ E
def tag (v : Dir × Pt) : Line := through v.1 v.2
def fiber (E : Finset Pt) (l : Line) := (incidences E).filter (fun v => tag v = l)
def heavy (E : Finset Pt) (t : ℕ) : Finset Line :=
  ((incidences E).image tag).filter (fun l => t ≤ (fiber E l).card)

theorem through_heavy {E : Finset Pt} {p : Pt} (hp : p ∈ E)
    (i : Dir) (t : ℕ) (h : t ≤ (fiber E (through i p)).card) :
    through i p ∈ heavy E t :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(i,p),mem_product.mpr ⟨mem_axes _, hp⟩,rfl⟩,h⟩

theorem heavy_count (E : Finset Pt) (t : ℕ) :
    (heavy E t).card * t ≤ 6 * E.card := by
  calc
    _ = ∑ _ ∈ heavy E t, t := by simp
    _ ≤ ∑ l ∈ heavy E t, (fiber E l).card := by
      exact sum_le_sum (fun l hl => (mem_filter.mp hl).2)
    _ = ((incidences E).filter (fun v => tag v ∈ heavy E t)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (incidences E).card := card_filter_le _ _
    _ = _ := by rw [incidences, card_product, axes_count]

theorem cross_count {S : Finset Pt} {L K : Finset Line}
    (h : ∀ p ∈ S, ∃ i j : Dir, through i p ∈ L ∧ through j p ∈ K ∧ i ≠ j) :
    S.card ≤ L.card * K.card := by
  classical
  choose! i j hi hj hn using h
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (through (i p) p, through (j p) p))
  · exact fun p hp => mem_product.mpr ⟨hi p hp, hj p hp⟩
  · intro p hp q _ heq
    simp only [through, Prod.mk.injEq] at heq
    exact intersection (hn p hp) (heq.1.2.trans (by rw [heq.1.1]))
      (heq.2.2.trans (by rw [heq.2.1]))

def fringe (R e : ℕ) : Finset Line :=
  axes ×ˢ (Icc ((R:ℤ) - e + 1) (R:ℤ) ∪ Icc (-(R:ℤ)) (-(R:ℤ)+e-1))

theorem fringe_count (R e : ℕ) : (fringe R e).card ≤ 12 * e := by
  rw [fringe, card_product, axes_count]
  apply le_trans (Nat.mul_le_mul_left 6 (card_union_le _ _))
  rw [Int.card_Icc, Int.card_Icc]
  omega

theorem near_fringe (R e : ℕ) (p : Pt) (i : Dir)
    (h : -(R:ℤ) ≤ coord i p ∧ coord i p ≤ R)
    (h' : coord i p < -(R:ℤ)+e ∨ (R:ℤ)-e < coord i p) :
    through i p ∈ fringe R e := by
  apply mem_product.mpr
  refine ⟨mem_axes _, ?_⟩
  simp only [through, mem_union, mem_Icc]
  omega

#print axioms mem_axes
#print axioms axes_count
#print axioms intersection
#print axioms through_heavy
#print axioms heavy_count
#print axioms cross_count
#print axioms fringe_count
#print axioms near_fringe
end OrchardAudit86.Hole
