import Orchard.WiringRelabel
import Mathlib.Order.Interval.Finset.Nat

/-!
# Consecutive positions of a geometric block

An enumeration is only constrained on its first `T.card` entries.
A two- or three-element reversal in a binary order exchanges the two
extreme positions of a consecutive block in any enumeration.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T B : Finset α} {R R' G : α → α → Prop} {v : ℕ → α}
  {i j k d n : ℕ}

structure Indexed (T : Finset α) (R : α → α → Prop) (v : ℕ → α) : Prop where
  inside : ∀ i < T.card, v i ∈ T
  onto : ∀ a ∈ T, ∃ i < T.card, v i = a
  order : ∀ i < T.card, ∀ j < T.card, R (v i) (v j) ↔ i < j

def mirror (k d i : ℕ) : ℕ :=
  if k ≤ i ∧ i < k+d then 2*k+d-1-i else i

theorem mirror_mem (hk : k+d ≤ n) (hi : i < n) : mirror k d i < n := by
  unfold mirror
  split <;> omega

theorem mirror_inside : (k ≤ mirror k d i ∧ mirror k d i < k+d) ↔ (k ≤ i ∧ i < k+d) := by
  unfold mirror
  split <;> omega

@[simp] theorem mirror_twice : mirror k d (mirror k d i) = i := by
  unfold mirror
  split_ifs <;> omega

theorem mirror_order :
    (if (k ≤ mirror k d i ∧ mirror k d i < k+d) ∧ (k ≤ mirror k d j ∧ mirror k d j < k+d)
      then mirror k d j < mirror k d i else mirror k d i < mirror k d j) ↔ i < j := by
  simp only [mirror_inside]
  unfold mirror
  split_ifs <;> omega

structure Consecutive (T B : Finset α) (v : ℕ → α) (k d : ℕ) : Prop where
  bound : k+d ≤ T.card
  interval : ∀ i < T.card, v i ∈ B ↔ k ≤ i ∧ i < k+d

namespace Indexed
variable (h : Indexed T R v)
include h

theorem inject (hi : i < T.card) (hj : j < T.card) (he : v i = v j) : i = j := by
  have h₁ := h.order _ hi _ hj
  have h₂ := h.order _ hj _ hi
  rw [he] at h₁ h₂
  have := h₁.symm.trans h₂
  omega

theorem relabel : Relabel (range T.card) T v :=
  ⟨fun _ hi => h.inside _ (mem_range.mp hi),
   fun _ hi _ hj => h.inject (mem_range.mp hi) (mem_range.mp hj),
   fun _ ha => by
     obtain ⟨i,hi,e⟩ := h.onto _ ha
     exact ⟨i,mem_range.mpr hi,e⟩⟩

variable [DecidableEq α]

theorem consecutive (hr : Reversal T B R R' G) (hc : B.card = d) (hd : 0 < d) :
    ∃ k, Consecutive T B v k d := by
  let P := (range T.card).filter fun i => v i ∈ B
  have hcard : P.card = d := by
    have he : T.filter (· ∈ B) = B := by
      ext b
      exact mem_filter.trans ⟨And.right,fun e => ⟨hr.subset e,e⟩⟩
    rw [← hc]
    simpa only [he] using h.relabel.filter_card (P := fun i => v i ∈ B)
      (Q := fun b => b ∈ B) (fun _ _ => Iff.rfl)
  have hP (i : ℕ) : i ∈ P ↔ i < T.card ∧ v i ∈ B := by simp [P]
  have hn : P.Nonempty := card_pos.mp (by omega)
  let k := P.min' hn
  have hk := (hP k).mp (min'_mem P hn)
  have hs : P ⊆ Ico k (k+d) := by
    intro i hi
    have hlo : k ≤ i := min'_le P _ hi
    obtain ⟨hi,hi'⟩ := (hP _).mp hi
    have hpre : Icc k i ⊆ P := by
      intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hj : j < T.card := by omega
      refine (hP _).mpr ⟨hj,?_⟩
      by_contra he
      have hcut := hr.interval _ hk.2 _ hi' _
        (mem_sdiff.mpr ⟨h.inside _ hj,he⟩)
      rw [h.order _ hj _ hk.1,h.order _ hj _ hi] at hcut
      have : i ≠ j := fun e => he (e ▸ hi')
      omega
    have he := card_le_card hpre
    rw [Nat.card_Icc,hcard] at he
    exact mem_Ico.mpr ⟨hlo,by omega⟩
  have he := eq_of_subset_of_card_le hs (by rw [Nat.card_Ico,hcard]; omega)
  refine ⟨k,?_,?_⟩
  · have hl : k+d-1 ∈ P := by rw [he,mem_Ico]; omega
    have := ((hP _).mp hl).1
    omega
  intro i hi
  specialize hP i
  rwa [he,mem_Ico,and_iff_right hi,iff_comm] at hP

theorem next (hr : Reversal T B R R' G) (hc : Consecutive T B v k d) :
    Indexed T R' (fun i => v (mirror k d i)) := by
  refine ⟨fun _ hi => h.inside _ (mirror_mem hc.bound hi),?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,e⟩ := h.onto _ ha
    exact ⟨mirror k d i,mirror_mem hc.bound hi,by simpa⟩
  intro i hi j hj
  have hi' := mirror_mem hc.bound hi
  have hj' := mirror_mem hc.bound hj
  rw [hr.update _ (h.inside _ hi') _ (h.inside _ hj')]
  simp only [hc.interval _ hi',hc.interval _ hj',h.order _ hi' _ hj',h.order _ hj' _ hi']
  exact mirror_order

end Indexed
end Orchard.Wiring

#print axioms Orchard.Wiring.Indexed.consecutive
#print axioms Orchard.Wiring.Indexed.next
