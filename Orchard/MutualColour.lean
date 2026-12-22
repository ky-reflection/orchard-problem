import Orchard.MutualIndex

/-!
# Colours of a labelled triple

The three distinct orbits are ordered only within their unordered
triple. A single orbit uses a lifted colour modulo three. When one
orbit occurs twice, reserve the third colour for the other orbit.
An auxiliary two-colouring is consulted only if both are complete.
-/

noncomputable section
open scoped Classical

namespace Orchard.Mutual

variable {G : Type*} [AddCommGroup G] {h x y z : G} {A : Finset G}
  {aux : G → G → G → G → ℤ}

def different {α : Type*} (x y z : α) : ℤ :=
  (({x,y,z} : Finset α).toList.idxOf x : ℤ) % 3

theorem different_swap {α : Type*} (x y z : α) : different x y z = different x z y := by
  unfold different
  rw [Finset.pair_comm y z]

theorem different_ne {α : Type*} {x y : α} (h : x ≠ y) (z : α) :
    different x y z ≠ different y x z := by
  unfold different
  rw [Finset.insert_comm y x]
  let L := ({x,y,z} : Finset α).toList
  have hx : x ∈ L := by simp [L]
  have hy : y ∈ L := by simp [L]
  have hn : L.length ≤ 3 := by
    rw [show L = ({x,y,z} : Finset α).toList by rfl,Finset.length_toList]
    have := Finset.card_insert_le x ({y,z} : Finset α)
    have := Finset.card_insert_le y ({z} : Finset α)
    rw [Finset.card_singleton] at this
    omega
  have h₀ := List.idxOf_lt_length_iff.mpr hx
  have h₁ := List.idxOf_lt_length_iff.mpr hy
  have hd : L.idxOf x ≠ L.idxOf y := fun he => h ((List.idxOf_inj hx).mp he)
  change (L.idxOf x : ℤ)%3 ≠ (L.idxOf y : ℤ)%3
  omega

def sameSlot (A : Finset G) (h x y z : G) : ℤ :=
  if period h = 0 then lineSlot (pos A h x) (pos A h y) (pos A h z)
  else cycleSlot (period h) (pos A h x) (pos A h y) (pos A h z)

def double (A : Finset G) (h x y z : G) : Prop :=
  0 < period h ∧ orbit h x = orbit h y ∧ orbit h x ≠ orbit h z ∧
  full A (orbit h x) ∧ full A (orbit h z)

def pairSlot (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) : ℤ :=
  if period h=0 ∨ ¬full A (orbit h x) then
    if pos A h y < pos A h x then 0 else 1
  else if full A (orbit h z) then aux h x y z % 2
  else twinSlot (period h) (pos A h x) (pos A h y) (pos A h z)

def slot (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) : ℤ :=
  let X := orbit h x
  let Y := orbit h y
  let Z := orbit h z
  if X = Y then
    if X = Z then sameSlot A h x y z else pairSlot A h aux x y z
  else if X = Z then pairSlot A h aux x z y
  else if Y = Z then 2
  else different X Y Z

theorem pair_range (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) :
    0 ≤ pairSlot A h aux x y z ∧ pairSlot A h aux x y z < 2 := by
  unfold pairSlot twinSlot
  split_ifs <;> omega

theorem slot_range (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) :
    0 ≤ slot A h aux x y z ∧ slot A h aux x y z < 3 := by
  have := pair_range A h aux x y z
  have := pair_range A h aux x z y
  unfold slot
  dsimp only
  split_ifs <;> first | omega | (unfold sameSlot lineSlot cycleSlot; split_ifs <;> omega) |
    (unfold different; omega)

theorem slot_swap (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) :
    slot A h aux x y z = slot A h aux x z y := by
  unfold slot
  dsimp only
  by_cases hy : orbit h x = orbit h y
  · by_cases hz : orbit h x = orbit h z
    · simp only [ite_eq_left hy,ite_eq_left hz,sameSlot,line_swap (pos A h x) (pos A h y),
        cycle_swap (period h) (pos A h x) (pos A h y)]
    simp only [ite_eq_left hy,ite_eq_right hz]
  by_cases hz : orbit h x = orbit h z
  · simp only [ite_eq_right hy,ite_eq_left hz]
  simp only [ite_eq_right hy,ite_eq_right hz,eq_comm (a := orbit h z) (b := orbit h y),
    different_swap (orbit h x) (orbit h y)]

theorem same_ne (A : Finset G) (he : orbit h x = orbit h y) (hne : x ≠ y) (z : G) :
    sameSlot A h x y z ≠ sameSlot A h y x z := by
  have ht := pos_inj A he hne
  unfold sameSlot
  split
  · exact line_ne ht
  rename_i hn
  exact cycle_ne (lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn)) ht

theorem pair_ne (he : orbit h x = orbit h y) (ho : orbit h x ≠ orbit h z) (hne : x ≠ y)
    (ha : double A h x y z → aux h x y z % 2 ≠ aux h y x z % 2) :
    pairSlot A h aux x y z ≠ pairSlot A h aux y x z := by
  have ht := pos_inj A he hne
  unfold pairSlot
  rw [← he]
  split
  · split_ifs <;> omega
  rename_i hn
  push Not at hn
  have hp : 0 < period h := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn.1)
  split
  · rename_i hfull
    exact ha ⟨hp,he,ho,hn.2,hfull⟩
  exact twin_ne hp ht

theorem slot_ne (hne : x ≠ y)
    (ha : double A h x y z → aux h x y z % 2 ≠ aux h y x z % 2) :
    slot A h aux x y z ≠ slot A h aux y x z := by
  unfold slot
  dsimp only
  by_cases he : orbit h x = orbit h y
  · rw [ite_eq_left he,ite_eq_left he.symm,← he]
    split
    · exact same_ne A he hne _
    rename_i h
    exact pair_ne he h hne ha
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
  by_cases hz : orbit h x = orbit h z
  · have hy : orbit h y ≠ orbit h z := fun hh => he (hz.trans hh.symm)
    rw [ite_eq_left hz,ite_eq_right hy,ite_eq_left hz]
    exact (pair_range _ _ _ _ _ _).2.ne
  rw [ite_eq_right hz]
  by_cases hy : orbit h y = orbit h z
  · rw [ite_eq_left hy,ite_eq_left hy]
    exact (pair_range _ _ _ _ _ _).2.ne'
  rw [ite_eq_right hy,ite_eq_right hy,ite_eq_right hz]
  exact different_ne he _

end Orchard.Mutual

#print axioms Orchard.Mutual.slot_range
#print axioms Orchard.Mutual.slot_swap
#print axioms Orchard.Mutual.slot_ne
