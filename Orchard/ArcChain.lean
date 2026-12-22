import Orchard.ArcRay

/-!
# Counting a translated interval through the pivot

When the two contacts are on different strings, the successive
labels from one mate to the other pass through the original pivot.
A returning strip continues the interval at one end. The first
row beyond the opposite end still belongs to the curve, and the
second string is forbidden to meet that row.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

variable {G : Type*} [AddCommGroup G] {X : Finset G} {P Q R δ : G}
  {n m h x y a b : ℕ}

def FreeStep (δ : G) (n : ℕ) : Prop := ∀ i, 0 < i → i < n → i • δ ≠ 0

theorem FreeStep.inj (h : FreeStep δ n) (P : G) :
    Set.InjOn (fun i : ℕ => P + i • δ) ↑(range n) := by
  have hh (i j : ℕ) (hi : i < j) (hj : j < n) (he : i • δ = j • δ) : False := by
    apply h (j-i) (by omega) (by omega)
    apply add_left_cancel (a := i • δ)
    rw [← add_smul,Nat.add_sub_of_le hi.le,add_zero,he]
  intro i hi j hj he
  have hm := add_left_cancel he
  rcases lt_trichotomy i j with h₁|h₁|h₁
  exacts [(hh i j h₁ (mem_range.mp hj) hm).elim,h₁,(hh j i h₁ (mem_range.mp hi) hm.symm).elim]

theorem FreeStep.neg (h : FreeStep δ n) : FreeStep (-δ) n := by
  intro i hi hj
  rw [smul_neg,neg_ne_zero]
  exact h i hi hj

theorem FreeStep.sub (h : FreeStep δ n) (hm : m ≤ n) : FreeStep δ m :=
  fun i hi hj => h i hi (hj.trans_le hm)

theorem FreeStep.count (h : FreeStep δ n)
    (hx : ∀ i < n, P + i • δ ∈ X) : n ≤ X.card := by
  have hc := card_le_card_of_injOn (fun i : ℕ => P + i • δ)
    (s := range n) (t := X) (fun i hi => hx i (mem_range.mp hi)) (h.inj P)
  rwa [card_range] at hc

structure Arm (X : Finset G) (P Q δ : G) (x : ℕ) : Prop where
  ends : P + x • δ = Q
  inside : ∀ t ≤ x, P + t • δ ∈ X
  avoids : ∀ t < x, P + t • δ ≠ Q

structure Across (X : Finset G) (R Q δ : G) (h : ℕ) : Prop where
  ends : R + h • δ = Q
  inside : ∀ t ≤ h, R + t • δ ∈ X
  avoids : ∀ t, 0 < t → t ≤ h → R + t • δ ≠ R

theorem Arm.join (hx : Arm X P Q δ x) (hy : Arm X P R (-δ) y)
    (hr : ∀ t ≤ x, P + t • δ ≠ R) : Across X R Q δ (x+y) := by
  have he : R + y • δ = P := by rw [← hy.ends,smul_neg,add_assoc,neg_add_cancel,add_zero]
  have h₁ (t : ℕ) (ht : y ≤ t) : R + t • δ = P + (t-y) • δ := by
    conv_lhs => rw [← Nat.add_sub_of_le ht,add_smul,← add_assoc,he]
  have h₂ (t : ℕ) (ht : t ≤ y) : R + t • δ = P + (y-t) • (-δ) := by
    rw [← he,smul_neg,show y=(y-t)+t by omega,add_smul,Nat.add_sub_cancel]
    abel
  constructor
  · rw [h₁ _ (by omega),Nat.add_sub_cancel]
    exact hx.ends
  · intro t ht
    by_cases hu : y ≤ t
    · rw [h₁ t hu]
      exact hx.inside _ (by omega)
    rw [h₂ t (by omega)]
    exact hy.inside _ (by omega)
  intro t ht ht'
  by_cases hu : y ≤ t
  · rw [h₁ t hu]
    exact hr _ (by omega)
  rw [h₂ t (by omega)]
  exact hy.avoids _ (by omega)

theorem ArcRay.room (hn : ArcRay X P Q R δ n) (hb : Across X R Q δ h) :
    n+h+2 ≤ X.card := by
  have he : R + (h+1) • δ = Q + δ := by rw [succ_nsmul,← add_assoc,hb.ends]
  have hf : FreeStep δ (n+h+2) := by
    intro i hi hu hz
    by_cases hi' : i ≤ h
    · exact hb.avoids i hi hi' (by rw [hz,add_zero])
    apply hn.late (i-(h+1)) (by omega)
    rw [← he,sub_eq_iff_eq_add,add_assoc,← add_smul,Nat.add_sub_of_le (by omega : h+1 ≤ i),
      hz,add_zero]
  apply hf.count (P := R - n • δ)
  intro i hi
  by_cases hu : i ≤ n
  · have hh : R - n • δ + i • δ = R - (n-i) • δ := by
      conv_lhs => rw [show n=(n-i)+i by omega,add_smul]
      abel
    rw [hh]
    exact hn.back _ (by omega)
  have hh : R - n • δ + i • δ = R + (i-n) • δ := by
    conv_lhs => rw [← Nat.add_sub_of_le (by omega : n ≤ i),add_smul]
    abel
  rw [hh]
  by_cases hu' : i-n ≤ h
  · exact hb.inside _ hu'
  rw [show i-n=h+1 by omega,he]
  exact hn.next

end Orchard.RealRows

#print axioms Orchard.RealRows.Arm.join
#print axioms Orchard.RealRows.ArcRay.room
