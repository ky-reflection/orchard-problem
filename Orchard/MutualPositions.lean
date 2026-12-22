import Mathlib.GroupTheory.OrderOfElement

/-!
# Colours on an integer run and a finite cycle

Lift both partner positions into the open interval of length n
starting at the pivot. Two opposite unit steps preserve their sum
as long as neither partner meets the pivot. Interchanging the pivot
and a partner changes the sum by one or two full turns.
-/

namespace Orchard.Mutual

variable {n x y z y' z' : ℤ}

def turn (n x y : ℤ) := if y < x then y+n else y

def lineSlot (x y z : ℤ) : ℤ := (if y < x then 1 else 0)+(if z < x then 1 else 0)

def cycleSlot (n x y z : ℤ) := ((x+turn n x y+turn n x z)/n)%3

def twinSlot (n x y z : ℤ) := ((x+turn n x y+z)/n)%2

theorem turn_next (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (hy' : 0 ≤ y' ∧ y' < n) (hn' : x ≠ y')
    (hs : y' = y+1 ∨ y' = y+1-n) :
    turn n x y' = turn n x y + 1 := by
  unfold turn
  split_ifs <;> omega

theorem line_next (hz : x ≠ z) (hy' : x ≠ y')
    (hs : y' = y+1) (ht : z = z'+1) :
    lineSlot x y' z' = lineSlot x y z := by
  unfold lineSlot
  split_ifs <;> omega

theorem line_ne (hy : x ≠ y) : lineSlot x y z ≠ lineSlot y x z := by
  unfold lineSlot
  split_ifs <;> omega

theorem line_swap (x y z : ℤ) : lineSlot x y z = lineSlot x z y := by
  unfold lineSlot
  omega

theorem cycle_swap (n x y z : ℤ) : cycleSlot n x y z = cycleSlot n x z y := by
  unfold cycleSlot
  rw [show x+turn n x y+turn n x z = x+turn n x z+turn n x y by omega]

theorem cycle_next (hy : turn n x y' = turn n x y + 1)
    (hz : turn n x z = turn n x z' + 1) :
    cycleSlot n x y' z' = cycleSlot n x y z := by
  unfold cycleSlot
  rw [show x+turn n x y'+turn n x z' = x+turn n x y+turn n x z by omega]

theorem twin_next (hy : turn n x y' = turn n x y + 1) (hz : z = z'+1) :
    twinSlot n x y' z' = twinSlot n x y z := by
  unfold twinSlot
  rw [show x+turn n x y'+z' = x+turn n x y+z by omega]

theorem div_turn (a : ℤ) (hn : 0 < n) : (a+n)/n = a/n+1 := by
  rw [Int.add_ediv_of_dvd_right (dvd_refl n),Int.ediv_self (by omega)]

theorem cycle_lt (hn : 0 < n) (h : x < y) :
    cycleSlot n x y z ≠ cycleSlot n y x z := by
  have hh : y+turn n y x+turn n y z = x+turn n x y+turn n x z+n ∨
      y+turn n y x+turn n y z = x+turn n x y+turn n x z+n+n := by
    unfold turn
    split_ifs <;> omega
  unfold cycleSlot
  rcases hh with he|he
  · rw [he,div_turn _ hn]
    omega
  rw [he,div_turn _ hn,div_turn _ hn]
  omega

theorem cycle_ne (hn : 0 < n) (h : x ≠ y) :
    cycleSlot n x y z ≠ cycleSlot n y x z := by
  rcases lt_or_gt_of_ne h with h|h
  · exact cycle_lt hn h
  exact (cycle_lt hn h).symm

theorem twin_lt (hn : 0 < n) (h : x < y) :
    twinSlot n x y z ≠ twinSlot n y x z := by
  have hh : y+turn n y x+z = x+turn n x y+z+n := by
    unfold turn
    split_ifs <;> omega
  unfold twinSlot
  rw [hh,div_turn _ hn]
  omega

theorem twin_ne (hn : 0 < n) (h : x ≠ y) :
    twinSlot n x y z ≠ twinSlot n y x z := by
  rcases lt_or_gt_of_ne h with h|h
  · exact twin_lt hn h
  exact (twin_lt hn h).symm

end Orchard.Mutual

#print axioms Orchard.Mutual.turn_next
#print axioms Orchard.Mutual.cycle_ne
#print axioms Orchard.Mutual.twin_ne
