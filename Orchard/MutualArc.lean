import Orchard.MutualIndex

/-!
# Open arcs on a finite cycle

For three distinct sites, their three pairwise arcs avoiding the
opposite site have disjoint interiors. We will only use a fourth
site already known to be strictly inside one of the arcs.
-/

namespace Orchard.Mutual

def between (a b c : ℤ) : Prop := a < c ∧ c < b ∨ b < c ∧ c < a

def arc (n x y z w : ℤ) : Prop :=
  between (turn n x y) (turn n x z) (turn n x w)

variable {n x y z w : ℤ}

theorem arc_swap (h : arc n x y z w) : arc n x z y w := h.symm

theorem arc_disjoint (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (hz : 0 ≤ z ∧ z < n) (hw : 0 ≤ w ∧ w < n)
    (hn : x ≠ y) (hn' : x ≠ z) (ha : arc n x y z w) :
    ¬arc n y x z w := by
  unfold arc between turn at *
  split_ifs at * <;> omega

end Orchard.Mutual

#print axioms Orchard.Mutual.arc_disjoint
