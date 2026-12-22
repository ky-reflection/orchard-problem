import Orchard.WiringSchedule

/-!
# Alternating-edge potential

Count strict X ascents across disjoint edges (1,2), (3,4), ... of
the current order. A three-block reversal uses one such ascent and
creates at most one. A two-block reversal on one of these edges costs
one ascent, and a two-block reversal between edges adds at most two.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {X Y : α → ℝ} {v : ℕ → α} {k m : ℕ}

def up (X : α → ℝ) (v : ℕ → α) (i : ℕ) : ℕ :=
  if X (v (2*i)) < X (v (2*i+1)) then 1 else 0

def ascents (m : ℕ) (X : α → ℝ) (v : ℕ → α) := ∑ i ∈ range m, up X v i

theorem up_le_one (X : α → ℝ) (v : ℕ → α) (i : ℕ) : up X v i ≤ 1 := by
  unfold up
  split <;> decide

theorem up_reverse {d i : ℕ} (h : Move (2*m) X Y v k d)
    (hi : k ≤ 2*i) (hj : 2*i+1 < k+d) :
    up X v i = 1 ∧ up X (fun a => v (mirror k d a)) i = 0 := by
  have h₁ := (h.reversed _ _ hi (by omega : 2*i < 2*i+1) hj).1
  have he : k ≤ mirror k d (2*i+1) ∧ mirror k d (2*i+1) < mirror k d (2*i) ∧
      mirror k d (2*i) < k+d := by unfold mirror; split_ifs <;> omega
  have h₂ := (h.reversed _ _ he.1 he.2.1 he.2.2).1
  simp only [up,ite_eq_left h₁,ite_eq_right h₂.not_gt,and_self]

theorem up_same {d i : ℕ} (v : ℕ → α)
    (hi : 2*i+1 < k ∨ k+d ≤ 2*i) :
    up X (fun a => v (mirror k d a)) i = up X v i := by
  have he : mirror k d (2*i) = 2*i ∧ mirror k d (2*i+1) = 2*i+1 := by
    unfold mirror
    split_ifs <;> omega
  simp only [up,he.1,he.2]

theorem gain_pair (h : Move (2*m) X Y v k 2) :
    ascents m X (fun a => v (mirror k 2 a)) + 3 * oddCost k ≤ ascents m X v + 2 := by
  have hb := h.bound
  let w := fun a => v (mirror k 2 a)
  have hk : k/2 ∈ range m := mem_range.mpr (by omega)
  by_cases he : k%2 = 0
  · have hs : ∀ i ∈ range m, up X w i + (if k/2 = i then 1 else 0) ≤ up X v i := by
      intro i hi
      by_cases hi : k/2 = i
      · obtain ⟨h₁,h₂⟩ := up_reverse (i := i) h (by omega) (by omega)
        rw [ite_eq_left hi,h₁,h₂]
      rw [ite_eq_right hi,up_same v (by omega)]
      exact le_rfl
    have hg := sum_le_sum hs
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hk] at hg
    simp only [ascents,oddCost,ite_eq_left he]
    unfold w at hg
    omega
  have hl : (k+1)/2 ∈ range m := mem_range.mpr (by omega)
  have hs : ∀ i ∈ range m, up X w i ≤
      up X v i + (if k/2 = i then 1 else 0) + (if (k+1)/2 = i then 1 else 0) := by
    intro i hi
    have := up_le_one X w i
    by_cases ha : k/2 = i
    · rw [ite_eq_left ha]; omega
    by_cases hc : (k+1)/2 = i
    · rw [ite_eq_left hc]; omega
    rw [ite_eq_right ha,ite_eq_right hc,up_same v (by omega)]
    exact le_rfl
  have hg := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left hk,ite_eq_left hl] at hg
  simp only [ascents,oddCost,ite_eq_right he]
  unfold w at hg
  omega

theorem gain_triple (h : Move (2*m) X Y v k 3) :
    ascents m X (fun a => v (mirror k 3 a)) ≤ ascents m X v := by
  have hb := h.bound
  let w := fun a => v (mirror k 3 a)
  let i₀ := (k+1)/2
  let i₁ := if k%2 = 0 then k/2+1 else k/2
  have hk : i₀ ∈ range m := mem_range.mpr (by unfold i₀; omega)
  have hl : i₁ ∈ range m := mem_range.mpr (by unfold i₁; split <;> omega)
  have hs : ∀ i ∈ range m, up X w i + (if i₀ = i then 1 else 0) ≤
      up X v i + (if i₁ = i then 1 else 0) := by
    intro i hi
    by_cases ha : i₀ = i
    · unfold i₀ at ha
      obtain ⟨h₁,h₂⟩ := up_reverse (i := i) h (by omega) (by omega)
      rw [ite_eq_left ha,h₁,h₂]
      omega
    rw [ite_eq_right ha]
    by_cases hc : i₁ = i
    · have := up_le_one X w i
      rw [ite_eq_left hc]; omega
    have hdist : 2*i+1 < k ∨ k+3 ≤ 2*i := by
      unfold i₀ at ha
      unfold i₁ at hc
      split at hc <;> omega
    rw [ite_eq_right hc,up_same v hdist]
  have hg := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left hk,ite_eq_left hl] at hg
  exact Nat.le_of_add_le_add_right hg

end Orchard.Wiring

#print axioms Orchard.Wiring.gain_pair
#print axioms Orchard.Wiring.gain_triple
