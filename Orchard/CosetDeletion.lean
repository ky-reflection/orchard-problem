import Orchard.ClosedCoset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Deleting points from a complete coset

Three events mark whether the first, second or completing member is
deleted. Each pairwise overlap injects into the ordered distinct pairs
of deleted members. This gives a lower bound on the loss without
dividing an integer by two.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s u : Finset G}

theorem completionPairs_mono (κ : G) (hu : u ⊆ s) :
    completionPairs κ u ⊆ completionPairs κ s := by
  intro a ha
  obtain ⟨hx, hy, hz, hd⟩ := mem_completionPairs.mp ha
  exact mem_completionPairs.mpr ⟨hu hx, hu hy, hu hz, hd⟩

/-- The only incomplete distinct pairs through `x` come from tangency at one endpoint. -/
theorem CompletionClosed.card_incomplete_le (hs : CompletionClosed κ s)
    {x : G} (hx : x ∈ s)
    (h₂ : (s.filter fun y => (2 : ℕ) • y = κ - x).card ≤ 4) :
    ((s.erase x).filter fun y => (x, y) ∉ completionPairs κ s).card ≤ 5 := by
  let f := s.filter fun y => (2 : ℕ) • y = κ - x
  have hsub : (s.erase x).filter (fun y => (x, y) ∉ completionPairs κ s) ⊆
      insert (κ - (x + x)) f := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    by_cases ha : κ - (x + y) = x
    · rw [sub_eq_iff_eq_add] at ha
      exact mem_insert.mpr (.inl (by rw [ha]; abel))
    by_cases hb : κ - (x + y) = y
    · rw [sub_eq_iff_eq_add] at hb
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hy, by rw [hb, two_nsmul]; abel⟩))
    exact False.elim (hn (mem_completionPairs.mpr ⟨hx, hy, hs _ hx _ hy, hne.symm, ha, hb⟩))
  exact (card_le_card hsub).trans ((card_insert_le _ f).trans (Nat.succ_le_succ h₂))

/-- In a full coset, at least `|s|-6` ordered pairs start at each deleted point. -/
theorem CompletionClosed.card_deleted_first_ge (hs : CompletionClosed κ s) (u : Finset G)
    (h₂ : ∀ t : G, (s.filter fun y => (2 : ℕ) • y = t).card ≤ 4) :
    (s.card - 6) * (s \ u).card ≤
      ((completionPairs κ s).filter fun a => a.1 ∈ s \ u).card := by
  apply mul_card_image_le_card_of_maps_to (f := Prod.fst) (fun _ h => (mem_filter.mp h).2)
  intro x hx
  have hx' := (mem_sdiff.mp hx).1
  have h := hs.card_incomplete_le hx' (h₂ _)
  have he := card_filter_add_card_filter_not (s := s.erase x)
    (fun y => (x, y) ∈ completionPairs κ s)
  rw [card_erase_of_mem hx'] at he
  have hl : s.card - 6 ≤ ((s.erase x).filter fun y => (x, y) ∈ completionPairs κ s).card :=
    by omega
  refine hl.trans (card_le_card_of_injOn (fun y => (x, y)) ?_ ?_)
  · intro y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).2, hx⟩, rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h

/-- Bonferroni bound for three deleted positions, valid even without closure. -/
theorem card_completionPairs_deletion_overlap (κ : G) (hu : u ⊆ s) :
    (completionPairs κ u).card +
      3 * ((completionPairs κ s).filter fun a => a.1 ∈ s \ u).card ≤
    (completionPairs κ s).card + 3 * (s \ u).offDiag.card := by
  let d := s \ u
  let P := completionPairs κ s
  let Q := completionPairs κ u
  let A := P.filter fun a => a.1 ∈ d
  let B := P.filter fun a => a.2 ∈ d
  let C := P.filter fun a => κ - (a.1 + a.2) ∈ d
  change Q.card + 3 * A.card ≤ P.card + 3 * d.offDiag.card
  have hab : A.card ≤ B.card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨x, y⟩ h
    obtain ⟨hp, hd⟩ := mem_filter.mp h
    obtain ⟨hx, hy, hz, hxy, hzx, hzy⟩ := mem_completionPairs.mp hp
    refine mem_filter.mpr ⟨mem_completionPairs.mpr ⟨hy, hx, ?_, hxy.symm, ?_, ?_⟩, hd⟩
    · simpa only [Prod.fst_swap, Prod.snd_swap, add_comm y x] using hz
    · simpa only [Prod.fst_swap, Prod.snd_swap, add_comm y x] using hzy
    · simpa only [Prod.fst_swap, Prod.snd_swap, add_comm y x] using hzx
  have hac : A.card ≤ C.card := by
    apply card_le_card_of_injOn (fun a => (κ - (a.1 + a.2), a.2))
    · rintro ⟨x, y⟩ h
      obtain ⟨hp, hd⟩ := mem_filter.mp h
      obtain ⟨hx, hy, hz, hxy, hzx, hzy⟩ := mem_completionPairs.mp hp
      have he : κ - (κ - (x + y) + y) = x := by abel
      change (κ - (x + y), y) ∈ C
      simp only [C, P, mem_filter, mem_completionPairs, he]
      exact ⟨⟨hz, hy, hx, hzy, hzx.symm, hxy⟩, hd⟩
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj] at h
      obtain ⟨h, rfl⟩ := h
      exact Prod.ext (add_right_cancel h) rfl
  have iab : (A ∩ B).card ≤ d.offDiag.card := by
    apply card_le_card
    intro a h
    obtain ⟨ha, hb⟩ := mem_inter.mp h
    obtain ⟨hp, hx⟩ := mem_filter.mp ha
    exact mem_offDiag.mpr ⟨hx, (mem_filter.mp hb).2, (mem_completionPairs.mp hp).2.2.2.1⟩
  have iac : (A ∩ C).card ≤ d.offDiag.card := by
    apply card_le_card_of_injOn (fun a => (a.1, κ - (a.1 + a.2)))
    · intro a h
      obtain ⟨ha, hc⟩ := mem_inter.mp h
      obtain ⟨hp, hx⟩ := mem_filter.mp ha
      exact mem_offDiag.mpr ⟨hx, (mem_filter.mp hc).2, (mem_completionPairs.mp hp).2.2.2.2.1.symm⟩
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl (add_left_cancel h)
  have ibc : (B ∩ C).card ≤ d.offDiag.card := by
    apply card_le_card_of_injOn (fun a => (κ - (a.1 + a.2), a.2))
    · intro a h
      obtain ⟨hb, hc⟩ := mem_inter.mp h
      obtain ⟨hp, hy⟩ := mem_filter.mp hb
      exact mem_offDiag.mpr ⟨(mem_filter.mp hc).2, hy, (mem_completionPairs.mp hp).2.2.2.2.2⟩
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj] at h
      obtain ⟨h, rfl⟩ := h
      exact Prod.ext (add_right_cancel h) rfl
  have hsub : A ∪ B ∪ C ⊆ P \ Q := by
    intro a ha
    rcases mem_union.mp ha with hab | hc
    · rcases mem_union.mp hab with ha | hb
      · obtain ⟨hp, hd⟩ := mem_filter.mp ha
        exact mem_sdiff.mpr ⟨hp, fun h => (mem_sdiff.mp hd).2 (mem_completionPairs.mp h).1⟩
      · obtain ⟨hp, hd⟩ := mem_filter.mp hb
        exact mem_sdiff.mpr ⟨hp, fun h => (mem_sdiff.mp hd).2 (mem_completionPairs.mp h).2.1⟩
    · obtain ⟨hp, hd⟩ := mem_filter.mp hc
      exact mem_sdiff.mpr ⟨hp, fun h => (mem_sdiff.mp hd).2 (mem_completionPairs.mp h).2.2.1⟩
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h₂
  have h₃ := card_union_le (A ∩ C) (B ∩ C)
  have h₄ := card_le_card hsub
  have h₅ := card_sdiff_add_card_eq_card (show Q ⊆ P from completionPairs_mono κ hu)
  omega

/-- Loss from deleting `r` points when `u` is the retained set.
The signed expression also works when fewer than five points remain. -/
theorem CompletionClosed.card_deletion_loss (hs : CompletionClosed κ s) (hu : u ⊆ s)
    (h₂ : ∀ t : G, (s.filter fun y => (2 : ℕ) • y = t).card ≤ 4) :
    ((completionPairs κ u).card : ℤ) + 3 * (s \ u).card * ((u.card : ℤ) - 5) ≤
      (completionPairs κ s).card := by
  have ha := hs.card_deleted_first_ge u h₂
  have hb := card_completionPairs_deletion_overlap κ hu
  have hc := card_sdiff_add_card_eq_card hu
  have hd : ((s.card : ℤ) - 6) * (s \ u).card ≤
      ((completionPairs κ s).filter fun a => a.1 ∈ s \ u).card := by
    have h := mul_le_mul_of_nonneg_right
      (show (s.card : ℤ) - 6 ≤ ((s.card - 6 : ℕ) : ℤ) by omega)
      (show (0 : ℤ) ≤ (s \ u).card by omega)
    exact h.trans (by exact_mod_cast ha)
  have he : (((s \ u).offDiag.card : ℕ) : ℤ) =
      ((s \ u).card : ℤ) * (s \ u).card - (s \ u).card := by
    rw [offDiag_card, Int.ofNat_sub (Nat.le_mul_self _), Nat.cast_mul]
  have hf : 3 * ((s \ u).card : ℤ) * ((u.card : ℤ) - 5) =
      3 * (((s.card : ℤ) - 6) * (s \ u).card) - 3 * (s \ u).offDiag.card := by
    rw [he, show (s.card : ℤ) = (s \ u).card + (u.card : ℤ) by omega]
    ring
  rw [hf]
  omega

/-- Upper bound on the ordered pairs after deletion, using only the doubling
fibre bound on the full set and the tripling fibre bound at `κ`. -/
theorem CompletionClosed.card_completionPairs_deleted_le (hs : CompletionClosed κ s)
    (hu : u ⊆ s) (h₂ : ∀ t : G, (s.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : (flexes κ s).card ≤ 3) :
    ((completionPairs κ u).card : ℤ) ≤
      (s.card : ℤ) * s.card - 3 * s.card + 6 - 3 * (s \ u).card * ((u.card : ℤ) - 5) := by
  have h := hs.card_deletion_loss hu h₂
  have hc := hs.card_completionPairs
  omega

end Orchard

#print axioms Orchard.CompletionClosed.card_incomplete_le
#print axioms Orchard.card_completionPairs_deletion_overlap
#print axioms Orchard.CompletionClosed.card_deletion_loss
#print axioms Orchard.CompletionClosed.card_completionPairs_deleted_le
