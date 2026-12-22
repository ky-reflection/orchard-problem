import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A sparse grid from two applications of the neighbourhood inequality. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.Grid

variable {X Y : Type*}

def mass (A : Finset X) (B : Finset Y) (E : X → Y → Prop) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if E x y then 1 else 0

theorem transpose (A : Finset X) (B : Finset Y) (E : X → Y → Prop) :
    mass A B E = mass B A (fun y x => E x y) := by
  unfold mass
  rw [sum_comm]

theorem rowCount (A : Finset X) (B : Finset Y) (E : X → Y → Prop) :
    mass A B E = ∑ x ∈ A, (B.filter (E x)).card := by
  simp [mass, sum_boole]

theorem select (A : Finset X) (B : Finset Y) (E : X → Y → Prop) (ha : A.Nonempty)
    {P : ℕ} (hp : A.card ≤ P) (hq : B.card ≤ P) :
    ∃ a ∈ A, mass A B E ^ 2 ≤ P^2 * mass A (B.filter (E a)) E := by
  let d := fun y => ∑ x ∈ A, if E x y then (1 : ℕ) else 0
  let f := fun x => mass A (B.filter (E x)) E
  have he : ∑ x ∈ A, f x = ∑ y ∈ B, d y ^ 2 := by
    have hf (x : X) : f x = ∑ y ∈ B, if E x y then d y else 0 := by
      unfold f
      rw [transpose]
      simp only [mass, sum_filter, d]
    simp_rw [hf]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sq]
    conv => rhs; lhs; unfold d
    rw [sum_mul]
    simp
  obtain ⟨a,ha',hmax⟩ := exists_max_image A f ha
  refine ⟨a,ha',?_⟩
  have hu : ∑ y ∈ B, d y ^ 2 ≤ A.card * f a := by
    rw [← he]
    exact (sum_le_card_nsmul A f _ hmax)
  have hc := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) d
  simp at hc
  rw [transpose]
  change (∑ y ∈ B, d y)^2 ≤ P^2 * f a
  rw [sq P, mul_assoc]
  exact hc.trans (Nat.mul_le_mul hq (hu.trans (Nat.mul_le_mul_right _ hp)))

/-- All retained edges are original edges. Their columns meet a single row,
and their rows meet a single column in the first restricted graph. -/
theorem extract (A : Finset X) (B : Finset Y) (E : X → Y → Prop)
    {P : ℕ} (hp : A.card ≤ P) (hq : B.card ≤ P) (hz : 0 < mass A B E) :
    ∃ a ∈ A, ∃ b ∈ B, E a b ∧
      mass A B E ^ 4 ≤ P^6 * mass (A.filter (fun x => E x b)) (B.filter (E a)) E := by
  have ha : A.Nonempty := by
    by_contra! h
    simp [h,mass] at hz
  obtain ⟨a,ha',hu⟩ := select A B E ha hp hq
  have hb : (B.filter (E a)).Nonempty := by
    by_contra! h
    rw [h] at hu
    have hpos : 0 < mass A B E ^ 2 := pow_pos hz _
    simp only [mass, sum_empty, sum_const_zero, mul_zero] at hu
    exact (not_lt_of_ge hu) hpos
  obtain ⟨b,hb',hv⟩ := select (B.filter (E a)) A (fun y x => E x y) hb
    ((card_filter_le _ _).trans hq) hp
  refine ⟨a,ha',b,(mem_filter.mp hb').1,(mem_filter.mp hb').2,?_⟩
  rw [transpose (B.filter (E a)) A, transpose (B.filter (E a)) (A.filter _)] at hv
  calc
    _ = (mass A B E ^ 2)^2 := by ring
    _ ≤ (P^2 * mass A (B.filter (E a)) E)^2 := Nat.pow_le_pow_left hu _
    _ = P^4 * mass A (B.filter (E a)) E ^2 := by ring
    _ ≤ _ := by
      rw [show P^6 = P^4 * P^2 by ring, mul_assoc]
      exact Nat.mul_le_mul_left _ hv

#print axioms extract
end Orchard.Grid
