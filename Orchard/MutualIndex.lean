import Orchard.MutualPositions
import Mathlib.Tactic.Abel

/-!
# Integer positions on the orbits of a fixed translation

Use an absent site as origin whenever there is one. A step between
two occupied sites then lifts to an honest integer step. For a
complete finite orbit only its residue modulo the order is needed.
-/

noncomputable section
open scoped Classical

namespace Orchard.Mutual

variable {G : Type*} [AddCommGroup G] {h x y : G} {A : Finset G}

def orbit (h x : G) : Set G := {y | ∃ i : ℤ, y=x+i • h}

def period (h : G) : ℤ := addOrderOf h

def full (A : Finset G) (C : Set G) : Prop := ∀ x ∈ C, x ∈ A

def origin (A : Finset G) (C : Set G) : G :=
  if full A C then Classical.epsilon (fun x => x ∈ C)
  else Classical.epsilon (fun x => x ∈ C ∧ x ∉ A)

def pos (A : Finset G) (h x : G) : ℤ :=
  Classical.epsilon (fun i : ℤ => x=origin A (orbit h x)+i • h) % period h

theorem mem_orbit (h x : G) : x ∈ orbit h x := ⟨0,by simp⟩

theorem orbit_step (h x : G) : orbit h (x+h)=orbit h x := by
  ext y
  constructor
  · rintro ⟨i,he⟩
    exact ⟨i+1,by rw [he,add_zsmul,one_zsmul]; abel⟩
  rintro ⟨i,he⟩
  exact ⟨i-1,by rw [he,sub_zsmul,one_zsmul]; abel⟩

theorem absent (ha : ¬full A (orbit h x)) :
    origin A (orbit h x) ∈ orbit h x ∧ origin A (orbit h x) ∉ A := by
  rw [origin,ite_eq_right ha]
  unfold full at ha
  push Not at ha
  exact Classical.epsilon_spec ha

theorem origin_mem (A : Finset G) (h x : G) : origin A (orbit h x) ∈ orbit h x := by
  by_cases ha : full A (orbit h x)
  · rw [origin,ite_eq_left ha]
    exact Classical.epsilon_spec ⟨x,mem_orbit h x⟩
  exact (absent ha).1

theorem period_mod (h : G) (i : ℤ) : (i % period h) • h = i • h := by
  have hmod : i % period h ≡ i [ZMOD period h] := Int.emod_emod _ _
  have he := addOrderOf_dvd_iff_zsmul_eq_zero (x := h) |>.mp (Int.modEq_iff_dvd.mp hmod)
  rw [sub_zsmul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he.symm

theorem decode (A : Finset G) (h x : G) :
    x=origin A (orbit h x)+pos A h x • h := by
  rw [pos,period_mod]
  apply Classical.epsilon_spec (p := fun i : ℤ => x=origin A (orbit h x)+i • h)
  obtain ⟨i,hi⟩ := origin_mem A h x
  exact ⟨-i,by rw [hi,neg_zsmul]; abel⟩

theorem pos_inj (A : Finset G) (he : orbit h x = orbit h y) (hne : x ≠ y) :
    pos A h x ≠ pos A h y := by
  intro hs
  have hx := decode A h x
  rw [he,hs,← decode] at hx
  exact hne hx

theorem pos_range (A : Finset G) (x : G) (hn : 0 < period h) :
    0 ≤ pos A h x ∧ pos A h x < period h := by
  unfold pos
  exact ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩

theorem pos_mod (A : Finset G) (h x : G) :
    pos A h (x+h) = (pos A h x+1) % period h := by
  have he : (pos A h x+1) • h = pos A h (x+h) • h := by
    apply add_left_cancel (a := origin A (orbit h x))
    rw [add_zsmul,one_zsmul,← add_assoc,← decode,← orbit_step h x,← decode]
  have hd : period h ∣ pos A h x+1-pos A h (x+h) := by
    rw [period,addOrderOf_dvd_iff_zsmul_eq_zero,sub_zsmul,← sub_eq_add_neg,sub_eq_zero]
    exact he
  have hs := Int.modEq_iff_dvd.mpr hd
  change pos A h (x+h) % period h = _ at hs
  unfold pos at hs ⊢
  rw [Int.emod_emod] at hs
  exact hs

theorem pos_step (A : Finset G) (h x : G) :
    pos A h (x+h) = pos A h x+1 ∨ pos A h (x+h) = pos A h x+1-period h := by
  rw [pos_mod]
  by_cases hn : period h = 0
  · left
    rw [hn,Int.emod_zero]
  have hp : 0 < period h := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn)
  obtain ⟨ha,hb⟩ := pos_range A x hp
  by_cases hs : pos A h x+1 < period h
  · exact .inl (Int.emod_eq_of_lt (by omega) hs)
  right
  rw [show pos A h x+1=period h by omega,Int.emod_self,sub_self]

theorem linear_step (hy : x+h ∈ A) (ha : ¬full A (orbit h x)) :
    pos A h (x+h) = pos A h x+1 := by
  rcases pos_step A h x with hs|hs
  · exact hs
  by_cases hn : period h = 0
  · omega
  have hp : 0 < period h := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn)
  have := pos_range A x hp
  have := pos_range A (x+h) hp
  have hz := decode A h (x+h)
  rw [show pos A h (x+h) = 0 by omega,zero_zsmul,add_zero,orbit_step] at hz
  exact False.elim ((absent ha).2 (hz ▸ hy))

theorem lifted_step (A : Finset G) (hp : 0 < period h) (he : orbit h x = orbit h y)
    (hne : x ≠ y+h) :
    turn (period h) (pos A h x) (pos A h (y+h)) = turn (period h) (pos A h x) (pos A h y)+1 :=
  turn_next (pos_range A x hp) (pos_range A y hp) (pos_range A (y+h) hp)
    (pos_inj A (he.trans (orbit_step h y).symm) hne) (pos_step _ _ _)

end Orchard.Mutual

#print axioms Orchard.Mutual.pos_step
#print axioms Orchard.Mutual.linear_step
#print axioms Orchard.Mutual.lifted_step
