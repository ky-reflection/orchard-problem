import Orchard.Chart
import Orchard.Lines
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Oriented cells of the real dual arrangement

An original p gives the plane p₁X + p₂Y + Z = 0. The sign set of
a vector records the originals on its positive side. Requiring zero
on a second set restricts the arrangement to a linear subspace. Strict
signs exclude the origin whenever there is a nonempty set of tests.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

abbrev V := Homogeneous

def val (p : Point) (x : V) : ℝ := p.1*x.x + p.2*x.y + x.z

def mix (x y : V) (a b : ℝ) : V :=
  ⟨a*x.x+b*y.x, a*x.y+b*y.y, a*x.z+b*y.z⟩

def signed (A : Finset Point) (p : Point) (x : V) : ℝ :=
  if p ∈ A then val p x else -val p x

def On (Z : Finset Point) (x : V) : Prop := ∀ p ∈ Z, val p x = 0

def Strict (S A : Finset Point) (x : V) : Prop := ∀ p ∈ S, 0 < signed A p x

def Weak (S A : Finset Point) (x : V) : Prop := ∀ p ∈ S, 0 ≤ signed A p x

def cells (S Z : Finset Point) : Finset (Finset Point) :=
  S.powerset.filter fun A => ∃ x, On Z x ∧ Strict S A x

def chambers (S : Finset Point) := cells S ∅

def transverse (p : Point) (Z : Finset Point) : Prop := ∃ v, On Z v ∧ val p v ≠ 0

variable {S T Z A B : Finset Point} {p q : Point} {x y : V}

theorem val_mix (p : Point) (x y : V) (a b : ℝ) :
    val p (mix x y a b) = a * val p x + b * val p y := by
  unfold val mix
  ring1

theorem signed_mix (A : Finset Point) (p : Point) (x y : V) (a b : ℝ) :
    signed A p (mix x y a b) = a * signed A p x + b * signed A p y := by
  unfold signed
  rw [val_mix]
  split <;> ring1

theorem signed_zero : signed A p x = 0 ↔ val p x = 0 := by
  unfold signed
  split <;> simp

theorem signed_ne : signed A p x ≠ 0 ↔ val p x ≠ 0 := not_congr signed_zero

theorem signed_congr (h : p ∈ A ↔ p ∈ B) : signed A p x = signed B p x := by
  simp only [signed, h]

theorem On.mix (hx : On Z x) (hy : On Z y) (a b : ℝ) : On Z (mix x y a b) := by
  intro p hp
  rw [val_mix, hx p hp, hy p hp, mul_zero, mul_zero, add_zero]

theorem On.insert (hx : On Z x) (h : val p x = 0) : On (insert p Z) x := by
  intro q hq
  rcases mem_insert.mp hq with rfl | hm
  · exact h
  · exact hx q hm

theorem On.mono (hx : On Z x) (h : T ⊆ Z) : On T x := fun p hp => hx p (h hp)

@[simp] theorem on_empty (x : V) : On ∅ x := by simp [On]

@[simp] theorem on_singleton : On {p} x ↔ val p x = 0 := by simp [On]

theorem Strict.mono (h : Strict S A x) (hs : T ⊆ S) : Strict T A x :=
  fun p hp => h p (hs hp)

theorem Strict.congr (h : Strict S A x) (ha : ∀ p ∈ S, p ∈ A ↔ p ∈ B) :
    Strict S B x := by
  intro p hp
  rw [← signed_congr (ha p hp)]
  exact h p hp

theorem Strict.ne (h : Strict S A x) (hp : p ∈ S) : val p x ≠ 0 :=
  signed_ne.mp (h p hp).ne'

theorem Strict.sign (h : Strict S A x) (hp : p ∈ S) :
    p ∈ A ↔ 0 < val p x := by
  have hh := h p hp
  by_cases ha : p ∈ A
  · simp only [signed, ite_eq_left ha] at hh
    exact iff_of_true ha hh
  · simp only [signed, ite_eq_right ha, neg_pos] at hh
    exact iff_of_false ha hh.not_gt

theorem Strict.positive_mix (hx : Strict S A x) (hy : Strict S A y) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : Strict S A (mix x y a b) := by
  intro p hp
  rw [signed_mix]
  exact add_pos (mul_pos ha (hx p hp)) (mul_pos hb (hy p hp))

/-- A sufficiently large positive multiple of an interior vector
    absorbs every fixed displacement, simultaneously on the finite set. -/
theorem Strict.eventually (hx : Strict S A x) (y : V) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, m ≤ t → Strict S A (mix x y t 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ => by simp [Strict]⟩
  | @insert p S hp ih =>
    obtain ⟨m, hm, hm'⟩ := ih (hx.mono (subset_insert _ _))
    have hpos := hx p (mem_insert_self _ _)
    let w := -signed A p y / signed A p x
    refine ⟨max m (w+1), hm.trans_le (le_max_left _ _), ?_⟩
    intro t ht q hq
    rcases mem_insert.mp hq with he | h
    · subst q
      have hlt : w < t := (lt_add_one w).trans_le ((le_max_right _ _).trans ht)
      have he := (div_lt_iff₀ hpos).mp hlt
      rw [signed_mix, one_mul]
      linarith only [he]
    · exact hm' t ((le_max_left _ _).trans ht) q h

theorem Strict.move (hx : Strict S A x) (y : V) : ∃ t : ℝ, Strict S A (mix x y t 1) := by
  obtain ⟨m,_,h⟩ := hx.eventually y
  exact ⟨m,h m le_rfl⟩

theorem mem_cells :
    A ∈ cells S Z ↔ A ⊆ S ∧ ∃ x, On Z x ∧ Strict S A x := by
  simp only [cells, mem_filter, mem_powerset]

theorem mem_chambers : A ∈ chambers S ↔ A ⊆ S ∧ ∃ x, Strict S A x := by
  simp only [chambers, mem_cells, on_empty, true_and]

theorem transverse_empty (p : Point) : transverse p ∅ :=
  ⟨⟨0,0,1⟩, on_empty _, by simp [val]⟩

theorem transverse_singleton (hpq : p ≠ q) : transverse p {q} := by
  by_cases h : p.1 = q.1
  · have h₂ : p.2 ≠ q.2 := fun he => hpq (Prod.ext h he)
    exact ⟨⟨0,1,-q.2⟩, by simp [val], by simpa [val, ← sub_eq_add_neg] using sub_ne_zero.mpr h₂⟩
  exact ⟨⟨1,0,-q.1⟩, by simp [val], by simpa [val, ← sub_eq_add_neg] using sub_ne_zero.mpr h⟩

theorem transverse.positive (ht : transverse p Z) : ∃ v, On Z v ∧ 0 < val p v := by
  obtain ⟨v, hv, hn⟩ := ht
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨mix v v 0 (-1), hv.mix hv _ _, by simpa [val_mix] using h⟩
  · exact ⟨v,hv,h⟩

end Orchard.Dual

#print axioms Orchard.Dual.Strict.eventually
#print axioms Orchard.Dual.transverse_singleton
