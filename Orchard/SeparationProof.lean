import Orchard.SeparationData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# From ordered triples to a short signed distance

For every three finite indices, the cut system must omit one of
the two alternating patterns on them. This is the only geometric
input to the decision tree. Averaging at a verified leaf yields
a pair which differs, or agrees, on at most three eighths of the cuts.
-/

open Finset

namespace Orchard.Separation

variable {α : Type} {L : Finset α} {code : α → ℕ} {ok : ℕ → Bool}
  {w n i j d : ℕ} {table : ℕ → ℕ}

def Admissible (L : Finset α) (code : α → ℕ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < 6 → ∃ b : Bool,
    ∀ x ∈ L, permit i j k b (code x) = true

def Witness (L : Finset α) (code : α → ℕ) : Prop :=
  ∃ w n : ℕ, 0 < n ∧ (∀ j < n, valid (edge w j) = true) ∧
    ∀ x ∈ L, 8*score w (code x) n ≤ 3*n

theorem every_true {f : ℕ → Bool} (h : every f n = true) (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (by omega : j ≤ n) with hj|rfl
    · exact ih h.2 hj
    exact h.1

theorem leaf_sound (h : leaf w n ok = true) (hn : 0 < n)
    (hc : ∀ x ∈ L, code x < 64) (hs : ∀ x ∈ L, ok (code x) = true) :
    Witness L code := by
  rw [leaf,Bool.and_eq_true] at h
  refine ⟨w,n,hn,fun j hj => every_true (f:=fun k => valid (edge w k)) h.1 hj,?_⟩
  intro x hx
  have hb := every_true h.2 (hc _ hx)
  simpa only [hs _ hx,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hb

theorem check_sound (h : check table d i ok = true)
    (ha : Admissible L code) (hc : ∀ x ∈ L, code x < 64) (hs : ∀ x ∈ L, ok (code x) = true) :
    Witness L code := by
  induction d generalizing i ok with
  | zero => simp [check] at h
  | succ d ih =>
    rw [check] at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,hl⟩,hr⟩ := h
      obtain ⟨b,hb⟩ := ha _ _ _ h₁ h₂ h₃
      cases b with
      | false => exact ih hl (fun x hx => Bool.and_eq_true_iff.mpr ⟨hs x hx,hb x hx⟩)
      | true => exact ih hr (fun x hx => Bool.and_eq_true_iff.mpr ⟨hs x hx,hb x hx⟩)
    exact leaf_sound h (by split <;> decide) hc hs

theorem short_distance (ha : Admissible L code) (hc : ∀ x ∈ L, code x < 64) :
    ∃ i j : ℕ, i < 7 ∧ j < 7 ∧ i ≠ j ∧ ∃ b : Bool,
      8 * (∑ x ∈ L, charge (code x) i j b) ≤ 3 * L.card := by
  obtain ⟨w,n,hn,hv,he⟩ := check_sound verified ha hc (fun _ _ => rfl)
  by_contra! h
  have hu (j : ℕ) (hj : j ≤ n) :
      (3*L.card+1)*j ≤ 8 * (∑ x ∈ L, score w (code x) j) := by
    induction j with
    | zero => simp [score]
    | succ j ih =>
      have hv' := hv j (by omega)
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hv'
      have hh := h _ _ hv'.1.1 hv'.1.2 hv'.2 ((edge w j).testBit 6)
      specialize ih (by omega)
      simp only [score,sum_add_distrib,Nat.mul_succ,Nat.mul_add]
      omega
  have hh := sum_le_sum he
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hlo := (hu n le_rfl).trans hh
  nlinarith

end Orchard.Separation

#print axioms Orchard.Separation.check_sound
#print axioms Orchard.Separation.short_distance
