import research.phase86.GPWindow
import Mathlib.Order.Interval.Finset.Nat
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

def part (N m i : ℕ) := (range N).filter fun j => i ≤ j ∧ j < i+m
def damage (N L : ℕ) (P : ℕ → Prop) (r : ℕ → ℕ) (i : ℕ) :=
  if i = N then L else gap (r i) (r (i+1)) + if ¬(P i ↔ P (i+1)) then L else 0

theorem slide (N m : ℕ) (d : ℕ → ℕ) :
    (∑ i ∈ range N, ∑ j ∈ part N m i, d j) ≤ m * ∑ j ∈ range N, d j := by
  unfold part
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have h : ((range N).filter fun i => i ≤ j ∧ j < i+m) ⊆ Ico (j+1-m) (j+1) := by
    intro i hi
    obtain ⟨_,h₀,h₁⟩ := mem_filter.mp hi
    exact mem_Ico.mpr (by omega)
  apply (card_le_card h).trans
  rw [Nat.card_Ico]
  omega

theorem gap_path (r : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    gap (r i) (r j) ≤ ∑ k ∈ Ico i j, gap (r k) (r (k+1)) := by
  induction j, h using Nat.le_induction with
  | base => simp [gap]
  | succ j h ih =>
    rw [sum_Ico_succ_top h]
    unfold gap at *
    omega

theorem cheap_window {N L m i : ℕ} {P : ℕ → Prop} {r : ℕ → ℕ}
    (hi : i ≤ N) (hp : P i)
    (hc : (∑ j ∈ part (N+1) m i, damage N L P r j) < L) :
    i+m ≤ N+1 ∧ (∀ j ∈ Ico i (i+m), P j) ∧
      ∀ j ∈ Ico i (i+m), ∀ k ∈ Ico i (i+m), gap (r j) (r k) ≤ L := by
  have each (j : ℕ) (hj : i ≤ j) (hn : j ≤ N) (he : j < i+m) : damage N L P r j < L :=
    lt_of_le_of_lt (single_le_sum (f := damage N L P r) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),hj,he⟩)) hc
  have bounded : i+m ≤ N+1 := by
    by_contra! he
    have t := each N hi le_rfl (by omega)
    simp [damage] at t
  refine ⟨bounded,?_,?_⟩
  · intro j hj0
    obtain ⟨hij,hj⟩ := mem_Ico.mp hj0
    clear hj0
    induction j, hij using Nat.le_induction with
    | base => exact hp
    | succ j hij ih =>
      have h := each j hij (by omega) (by omega)
      have hne : j ≠ N := by omega
      by_contra ht
      have fl : ¬(P j ↔ P (j+1)) := fun e => ht (e.mp (ih (by omega)))
      rw [damage,ite_eq_right hne,ite_eq_left fl] at h
      omega
  · intro j hj k hk
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hk
    have grow : gap (r j) (r k) ≤
        ∑ z ∈ Ico (min j k) (max j k), gap (r z) (r (z+1)) := by
      rcases le_total j k with he|he
      · rw [min_eq_left he,max_eq_right he]
        exact gap_path r he
      · rw [min_eq_right he,max_eq_left he,show gap (r j) (r k) = gap (r k) (r j) by
          unfold gap; omega]
        exact gap_path r he
    apply grow.trans
    apply le_trans _ hc.le
    have subs : Ico (min j k) (max j k) ⊆ part (N+1) m i := by
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    apply le_trans _ (sum_le_sum_of_subset subs)
    apply sum_le_sum
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
    rw [damage,ite_eq_right (by omega : z ≠ N)]
    exact Nat.le_add_right _ _

theorem damage_sum (N L : ℕ) (P : ℕ → Prop) (r : ℕ → ℕ) :
    (∑ j ∈ range (N+1), damage N L P r j) =
      (∑ j ∈ range N, gap (r j) (r (j+1))) + (flips N P).card*L + L := by
  rw [sum_range_succ,damage,ite_eq_left rfl]
  congr 1
  have h (i : ℕ) (hi : i ∈ range N) : damage N L P r i =
      gap (r i) (r (i+1)) + if ¬(P i ↔ P (i+1)) then L else 0 := by
    rw [damage,ite_eq_right (mem_range.mp hi).ne]
  rw [sum_congr rfl h,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  rfl

#print axioms slide
#print axioms gap_path
#print axioms cheap_window
#print axioms damage_sum
end
end OrchardAudit86.GP.Arc
