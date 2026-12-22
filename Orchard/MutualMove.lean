import Orchard.MutualColour

/-!
# Moving a column along a strip

Each step advances one partner and decreases the other. Moving
either one past the pivot would force a repeated central entry.
For two distinct orbits only the repeated orbit requires a colour
test, and its sign may be read from an integer lift if either orbit
has a missing point.
-/

noncomputable section
open scoped Classical

namespace Orchard.Mutual

variable {G : Type*} [AddCommGroup G] {h x y z : G} {A : Finset G}
  {aux : G → G → G → G → ℤ}

theorem single_move (A : Finset G) (he : orbit h x = orbit h y)
    (hf : orbit h x = orbit h z) (hy : x ≠ y+h) (hz : x ≠ z+h) :
    sameSlot A h x (y+h) z = sameSlot A h x y (z+h) := by
  unfold sameSlot
  split
  · rename_i hn
    have hu := pos_inj A (he.trans (orbit_step h y).symm) hy
    have hv := pos_inj A (hf.trans (orbit_step h z).symm) hz
    have h₁ := pos_step A h y
    have h₂ := pos_step A h z
    exact line_next hv hu (by omega) (by omega)
  rename_i hn
  have hp : 0 < period h := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn)
  exact cycle_next (lifted_step A hp he hy) (lifted_step A hp hf hz)

theorem pair_move (he : orbit h x = orbit h y) (ho : orbit h x ≠ orbit h z)
    (hy : x ≠ y+h) (hy' : y+h ∈ A) (hz' : z+h ∈ A)
    (ha : double A h x y z → aux h x (y+h) z % 2 = aux h x y (z+h) % 2) :
    pairSlot A h aux x (y+h) z = pairSlot A h aux x y (z+h) := by
  unfold pairSlot
  rw [orbit_step]
  split
  · rename_i hh
    have hu := pos_inj A (he.trans (orbit_step h y).symm) hy
    have ht : pos A h (y+h) = pos A h y+1 := by
      rcases hh with hn|hn
      · have := pos_step A h y
        omega
      exact linear_step hy' (he ▸ hn)
    split_ifs <;> omega
  rename_i hn
  push Not at hn
  have hp : 0 < period h := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn.1)
  split
  · rename_i hfull
    exact ha ⟨hp,he,ho,hn.2,hfull⟩
  rename_i ht
  exact twin_next (lifted_step A hp he hy) (linear_step hz' ht)

def moveRule (A : Finset G) (h : G) (aux : G → G → G → G → ℤ) (x y z : G) : Prop :=
  double A h x y z → aux h x (y+h) z % 2 = aux h x y (z+h) % 2

theorem move (hy : x ≠ y+h) (hz : x ≠ z+h) (hy' : y+h ∈ A) (hz' : z+h ∈ A)
    (ha : moveRule A h aux x y z) (hb : moveRule A h aux x z y) :
    slot A h aux x (y+h) z = slot A h aux x y (z+h) := by
  unfold slot
  dsimp only
  rw [orbit_step,orbit_step]
  by_cases he : orbit h x = orbit h y
  · rw [ite_eq_left he,ite_eq_left he]
    split
    · rename_i hf
      exact single_move A he hf hy hz
    rename_i ho
    exact pair_move he ho hy hy' hz' ha
  rw [ite_eq_right he,ite_eq_right he]
  split
  · rename_i hf
    exact (pair_move hf he hz hz' hy' hb).symm
  rfl

end Orchard.Mutual

#print axioms Orchard.Mutual.single_move
#print axioms Orchard.Mutual.pair_move
#print axioms Orchard.Mutual.move
