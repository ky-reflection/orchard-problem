import Orchard.WiringBudget

/-!
# Local rules when the alternating-edge bound is sharp

A boundary joins two consecutive pairs of positions. With four
ordinary moves on sixteen wires every ordinary move exchanges the
middle two positions of such a window, creating two ascents. A
triple move transfers an ascent from one pair to the other.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {X Y : α → ℝ} {v : ℕ → α} {j k d : ℕ}

theorem up_zero {i : ℕ} : up X v i = 0 ↔ ¬ X (v (2*i)) < X (v (2*i+1)) := by
  unfold up
  split <;> simp_all

theorem up_one {i : ℕ} : up X v i = 1 ↔ X (v (2*i)) < X (v (2*i+1)) := by
  unfold up
  split <;> simp_all

theorem local_change (X : α → ℝ) (v : ℕ → α) (hj : j < 7) (hk : 2*j ≤ k)
    (he : k+d ≤ 2*j+4) :
    let w := fun i => v (mirror k d i)
    ascents 8 X w + up X v j + up X v (j+1) =
      ascents 8 X v + up X w j + up X w (j+1) := by
  let w := fun i => v (mirror k d i)
  let H := ((range 8).erase j).erase (j+1)
  have hs (a : ℕ → α) :
      ascents 8 X a = (∑ i ∈ H, up X a i) + up X a (j+1) + up X a j := by
    have hj₁ : j ∈ range 8 := mem_range.mpr (by omega)
    have hj₂ : j+1 ∈ (range 8).erase j := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    unfold H
    rw [sum_erase_add _ _ hj₂,sum_erase_add _ _ hj₁]
    rfl
  have hsame : ∑ i ∈ H, up X w i = ∑ i ∈ H, up X v i := by
    apply sum_congr rfl
    intro i hi
    simp only [H,mem_erase,mem_range] at hi
    exact up_same v (by omega)
  change ascents 8 X w + up X v j + up X v (j+1) =
    ascents 8 X v + up X w j + up X w (j+1)
  rw [hs w,hs v,hsame]
  omega

def Allowed (X : α → ℝ) (v : ℕ → α) (j k d : ℕ) : Prop :=
  let a := X (v (2*j))
  let b := X (v (2*j+1))
  let c := X (v (2*j+2))
  let z := X (v (2*j+3))
  b < c ∧
    ((k = 2*j+1 ∧ d = 2 ∧ ¬ a < b ∧ ¬ c < z ∧ a < c ∧ b < z) ∨
     (k = 2*j ∧ d = 3 ∧ a < b ∧ ¬ c < z ∧ a < z) ∨
     (k = 2*j+1 ∧ d = 3 ∧ ¬ a < b ∧ c < z ∧ a < z))

theorem allowed_pair (hm : Move 16 X Y v k 2) (ho : oddCost k = 0)
    (hg : ascents 8 X (fun a => v (mirror k 2 a)) = ascents 8 X v + 2) :
    ∃ j < 7, Allowed X v j k 2 := by
  let j := k/2
  have hb := hm.bound
  have he : k = 2*j+1 := by unfold j; unfold oddCost at ho; split at ho <;> omega
  have hj : j < 7 := by omega
  let w := fun a => v (mirror k 2 a)
  have hl := local_change (k := k) (d := 2) X v hj (by omega) (by omega)
  change ascents 8 X w = _ at hg
  change ascents 8 X w + _ + _ = ascents 8 X v + up X w j + up X w (j+1) at hl
  have := up_le_one X w j
  have := up_le_one X w (j+1)
  have h₁ := up_zero.mp (show up X v j = 0 by omega)
  have h₂ := up_zero.mp (show up X v (j+1) = 0 by omega)
  have h₃ := up_one.mp (show up X w j = 1 by omega)
  have h₄ := up_one.mp (show up X w (j+1) = 1 by omega)
  have h₀ := (hm.reversed (2*j+1) (2*j+2) (by omega) (by omega) (by omega)).1
  refine ⟨j,hj,h₀,.inl ⟨he,rfl,h₁,?_,?_,?_⟩⟩
  · simpa only [show 2*(j+1) = 2*j+2 by omega] using h₂
  · unfold w at h₃
    rwa [show mirror k 2 (2*j) = 2*j by unfold mirror; split <;> omega,
      show mirror k 2 (2*j+1) = 2*j+2 by unfold mirror; split <;> omega] at h₃
  unfold w at h₄
  rwa [show mirror k 2 (2*(j+1)) = 2*j+1 by unfold mirror; split <;> omega,
    show mirror k 2 (2*(j+1)+1) = 2*j+3 by unfold mirror; split <;> omega] at h₄

theorem allowed_triple (hm : Move 16 X Y v k 3)
    (hg : ascents 8 X (fun a => v (mirror k 3 a)) = ascents 8 X v) :
    ∃ j < 7, Allowed X v j k 3 := by
  let j := k/2
  have hb := hm.bound
  have hk : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
  have hj : j < 7 := by omega
  let w := fun a => v (mirror k 3 a)
  have hl := local_change (k := k) (d := 3) X v hj (by omega) (by omega)
  change ascents 8 X w = _ at hg
  change ascents 8 X w + up X v j + up X v (j+1) =
    ascents 8 X v + up X w j + up X w (j+1) at hl
  have h₀ := (hm.reversed (2*j+1) (2*j+2) (by omega) (by omega) (by omega)).1
  refine ⟨j,hj,h₀,.inr ?_⟩
  rcases hk with he|he
  · obtain ⟨hu,hw⟩ := up_reverse (m := 8) (i := j) hm (by omega) (by omega)
    change up X w j = 0 at hw
    have := up_le_one X w (j+1)
    have h₁ := up_zero.mp (show up X v (j+1) = 0 by omega)
    have h₂ := up_one.mp (show up X w (j+1) = 1 by omega)
    refine .inl ⟨he,rfl,up_one.mp hu,?_,?_⟩
    · simpa only [show 2*(j+1) = 2*j+2 by omega] using h₁
    unfold w at h₂
    rwa [show mirror k 3 (2*(j+1)) = 2*j by unfold mirror; split <;> omega,
      show mirror k 3 (2*(j+1)+1) = 2*j+3 by unfold mirror; split <;> omega] at h₂
  obtain ⟨hu,hw⟩ := up_reverse (m := 8) (i := j+1) hm (by omega) (by omega)
  change up X w (j+1) = 0 at hw
  have := up_le_one X w j
  have h₁ := up_zero.mp (show up X v j = 0 by omega)
  have h₂ := up_one.mp (show up X w j = 1 by omega)
  refine .inr ⟨he,rfl,h₁,?_,?_⟩
  · simpa only [show 2*(j+1) = 2*j+2 by omega] using up_one.mp hu
  unfold w at h₂
  rwa [show mirror k 3 (2*j) = 2*j by unfold mirror; split <;> omega,
    show mirror k 3 (2*j+1) = 2*j+3 by unfold mirror; split <;> omega] at h₂

end Orchard.Wiring

#print axioms Orchard.Wiring.allowed_pair
#print axioms Orchard.Wiring.allowed_triple
