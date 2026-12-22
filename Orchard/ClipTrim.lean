import Orchard.ClipWidth

/-!
# Trimming both ends of the transverse score

Complementary columns permute each centred interval. The same gap
estimate applies there, with no payment for the unused endpoints.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

def clipTrimLocal (m u t T B : ℕ) :=
  let r := m-2*t
  max (r*((T-B)+clipValue T B ((m+u)/2)))
    (max (((List.range r).map fun i => clipSeparate u T B (i+t)).sum)
      (((List.range r).map fun i => clipOutside u T B (i+t)).sum))

def clipTrim (A m t T B : ℕ) :=
  let u := A-2*m
  let r := m-2*t
  min (2*r*clipValue T B ((A-3)/2))
    (if m ≤ u then 2*r*(T-B) else clipTrimLocal m u t T B)

namespace Clip

theorem trimmed (m t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Ico t (m-t), f i = ((List.range (m-2*t)).map fun i => f (i+t)).sum := by
  rw [← sum_range]
  apply sum_bij' (fun i _ => i-t) (fun i _ => i+t)
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i hi
    rw [mem_Ico] at hi
    omega
  · intro i hi
    omega
  · intro i hi
    rw [mem_Ico] at hi
    rw [Nat.sub_add_cancel hi.1]

theorem trimmed_reverse (m t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Ico t (m-t), f (m-1-i) = ((List.range (m-2*t)).map fun i => f (i+t)).sum := by
  rw [← trimmed]
  apply sum_bij' (fun i _ => m-1-i) (fun i _ => m-1-i)
  all_goals intro i hi; rw [mem_Ico] at hi
  · rw [mem_Ico]; omega
  · rw [mem_Ico]; omega
  · omega
  · omega

theorem sum_trimmed (x y : Entry) (m u t T B : ℕ) :
    ∑ i ∈ Ico t (m-t), account x y m u T B i (m-1-i) ≤ clipTrimLocal m u t T B := by
  cases x <;> cases y <;> simp only [account,clipTrimLocal]
  all_goals first
    | exact (trimmed _ _ _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    | exact (trimmed _ _ _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
    | exact (trimmed_reverse _ _ _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    | exact (trimmed_reverse _ _ _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
    | rw [sum_const,Nat.card_Ico,show m-t-t=m-2*t by omega,smul_eq_mul]
      exact le_max_left _ _

theorem constant {m t K : ℕ} (f : ℕ → ℕ)
    (he : ∀ i, i < m → f i ≤ 2*K) :
    (∑ i ∈ Ico t (m-t), f i) ≤ 2*(m-2*t)*K := by
  have hh := sum_le_sum (s := Ico t (m-t)) (f := f) (g := fun _ => 2*K) (by
    intro i hi
    exact he i (by have := mem_Ico.mp hi; omega))
  rwa [sum_const,Nat.card_Ico,show m-t-t=m-2*t by omega,smul_eq_mul,← mul_assoc,
    mul_comm _ 2] at hh

end Clip
end Orchard.RealRows

#print axioms Orchard.RealRows.Clip.sum_trimmed
