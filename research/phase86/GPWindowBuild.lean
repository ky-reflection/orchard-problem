import research.phase86.GPWindowCost
import research.phase86.GPWindowLoad

namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

theorem one_change {N : ℕ} (P : ℕ → Prop) (hm : ∀ i j : ℕ, i ≤ j → P i → P j) :
    (flips N P).card ≤ 1 := by
  apply card_le_one.mpr
  have sides (i : ℕ) (hi : i ∈ flips N P) : ¬P i ∧ P (i+1) := by
    have hne := (mem_filter.mp hi).2
    have hn : ¬P i := fun h => hne (iff_of_true h (hm _ _ (by omega) h))
    exact ⟨hn,of_not_not (fun h => hne (iff_of_false hn h))⟩
  intro i hi j hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((sides j hj).1 (hm _ _ h (sides i hi).2))
  · exact h
  · exact False.elim ((sides i hi).1 (hm _ _ h (sides j hj).2))

variable {N m L : ℕ} {q : ℕ → Point} {X : Finset Point} {R : Point → ℕ}
variable {right : Bool} {z : Point} {l r : ℝ} {D : Finset ℝ}

theorem Track.slice_changes (h : Track q N) (right : Bool) (z : Point) (l r : ℝ) :
    (flips N (fun i => inSlice right z l r (q i))).card ≤ 65 := by
  have hs : (flips N (fun i => sameSide right z (q i))).card ≤ 1 := by
    cases right
    · have hu := one_change (N := N) (fun i => z.1 ≤ (q i).1)
        (fun i j hij hi => hi.trans (h.mono hij))
      have eq : flips N (fun i => sameSide false z (q i)) =
          flips N (fun i => z.1 ≤ (q i).1) := by
        ext i
        simp only [flips,mem_filter,sameSide,Bool.false_eq_true,ite_false]
        rw [← not_le (a := z.1),← not_le (a := z.1),not_iff_not]
      exact eq ▸ hu
    · exact one_change (fun i => z.1 < (q i).1) (fun i j hij hi => hi.trans_le (h.mono hij))
  exact (combine_flips N _ _ And).trans (Nat.add_le_add hs (h.window_changes z l r false))

def expense (q : ℕ → Point) (N L : ℕ) (right : Bool) (z : Point) (l r : ℝ) (D : Finset ℝ) :=
  damage N L (fun i => inSlice right z l r (q i)) (fun i => angleRank D (radial z (q i)))

theorem Track.expense_bound (h : Track q N) (right : Bool) (z : Point) (l r : ℝ)
    (D : Finset ℝ) (L : ℕ) :
    (∑ j ∈ range (N+1), expense q N L right z l r D j) ≤ 66*L + 32*D.card := by
  unfold expense
  rw [damage_sum]
  have h₁ := Nat.mul_le_mul_right L (h.slice_changes right z l r)
  have h₂ := h.total_motion z D
  omega

theorem block_of_cheap {k i : ℕ} (hm : 1 ≤ m) (hi : i ≤ N)
    (hmem : ∀ j < N+1, q j ∈ X ∧ R (q j) = k)
    (honto : ∀ p ∈ X, R p = k → ∃ j < N+1, q j = p)
    (hord : ∀ j t, j < t → t < N+1 → (q j).1 < (q t).1)
    (hd : ∀ p ∈ X, inSlice right z l r p → radial z p ∈ D)
    (hp : inSlice right z l r (q i))
    (hc : (∑ j ∈ part (N+1) m i, expense q N L right z l r D j) < L) :
    ∃ T, Block R X (q i) z D m L T := by
  obtain ⟨he,hp',hg⟩ := cheap_window hi hp hc
  let J := Ico i (i+m)
  have ih : i ∈ J := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have low (u : ℕ) (hu : u ∈ J) : i ≤ u := (mem_Ico.mp hu).1
  have high (u : ℕ) (hu : u ∈ J) : u < N+1 := (mem_Ico.mp hu).2.trans_le he
  have sub : J.image q ⊆ X := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact (hmem j (high _ hj)).1
  have inj : Set.InjOn q ↑J := by
    intro j hj t ht eq
    rcases lt_trichotomy j t with h|h|h
    · exact False.elim ((hord j t h (high _ ht)).ne (congrArg Prod.fst eq))
    · exact h
    · exact False.elim ((hord t j h (high _ hj)).ne (congrArg Prod.fst eq.symm))
  refine ⟨J.image q,mem_image_of_mem _ ih,sub,?_,?_,?_,?_,⟨right,?_⟩,?_,?_⟩
  · rw [card_image_of_injOn inj]
    unfold J
    rw [Nat.card_Ico]; omega
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact (hmem j (high _ hj)).2.trans (hmem i (high _ ih)).2.symm
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rcases (low j hj).eq_or_lt with h|h
    · rw [h]
    · exact (hord i j h (high _ hj)).le
  · intro u hu v hv hr hl htop
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨t,_,rfl⟩ := honto v hv (hr.trans (hmem i (high _ ih)).2)
    have ht : i ≤ t := le_of_not_gt (fun h => hl.not_gt (hord _ _ h (high _ ih)))
    have ht' : t ≤ j := le_of_not_gt (fun h => htop.not_gt (hord _ _ h (by assumption)))
    exact mem_image_of_mem q (mem_Ico.mpr ⟨ht,ht'.trans_lt (mem_Ico.mp hj).2⟩)
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact (hp' j hj).1
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact hd _ (hmem _ (high _ hj)).1 (hp' j hj)
  · intro u hu v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact hg j hj t ht

#print axioms one_change
#print axioms Track.slice_changes
#print axioms Track.expense_bound
#print axioms block_of_cheap
end
end OrchardAudit86.GP.Arc
