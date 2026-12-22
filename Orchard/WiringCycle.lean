import Orchard.WiringSaturated

/-!
# Joining three saturated sectors

The tie order reverses inside every doubled fibre between consecutive
sweeps. After the third reversal the primary and secondary coordinates
are both negated. This would make the composition of three certified
routes exactly the reversal of sixteen positions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open Orbit

variable {α : Type} {T : Finset α} {X Y Z : α → ℝ} {u : ℕ → α} {i j : ℕ}

theorem toggle_info (hi : i < 16) :
    i ^^^ 1 < 16 ∧ (i ^^^ 1) ^^^ 1 = i ∧ (i ^^^ 1)/2 = i/2 ∧
      (i ^^^ 1)+i = 4*(i/2)+1 := by
  exact of_decide_eq_true (all_true
    (p := fun a => decide (a ^^^ 1 < 16 ∧ (a ^^^ 1) ^^^ 1 = a ∧ (a ^^^ 1)/2 = a/2 ∧
      (a ^^^ 1)+a = 4*(a/2)+1)) (n := 16) (by decide +kernel) hi)

theorem Indexed.flip_ties (h : Indexed T (Before X Y) u) (ht : T.card = 16)
    (hx : Twice T X) (hz : ∀ a b, X a = X b → (Z a < Z b ↔ Y b < Y a)) :
    Indexed T (Before X Z) (fun i => u (i ^^^ 1)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [ht] at hi
    exact h.inside _ (ht.symm ▸ (toggle_info hi).1)
  · intro a ha
    obtain ⟨i,hi,he⟩ := h.onto _ ha
    rw [ht] at hi ⊢
    have hu := toggle_info hi
    exact ⟨_,hu.1,(congrArg u hu.2.1).trans he⟩
  intro i hi j hj
  rw [ht] at hi hj
  obtain ⟨hi',_,hi₁,hi₂⟩ := toggle_info hi
  obtain ⟨hj',_,hj₁,hj₂⟩ := toggle_info hj
  have hu := h.column_lt hx ht hi' hj'
  have hv := h.column_lt hx ht hj' hi'
  by_cases he : X (u (i ^^^ 1)) = X (u (j ^^^ 1))
  · have hs : (i ^^^ 1)/2 = (j ^^^ 1)/2 := by
      exact le_antisymm (not_lt.mp fun e => (hv.mpr e).ne he.symm)
        (not_lt.mp fun e => (hu.mpr e).ne he)
    have hh := h.order _ (ht.symm ▸ hj') _ (ht.symm ▸ hi')
    rw [Before,← he] at hh
    rw [Before,hz _ _ he,← he]
    simp only [lt_self_iff_false,true_and,false_or] at hh ⊢
    rw [hh]
    omega
  have hdiff : (i ^^^ 1)/2 ≠ (j ^^^ 1)/2 := by
    intro e
    apply he
    rw [h.pair_value hx ht hi',h.pair_value hx ht hj',e]
  rw [Before,hu]
  simp only [he,false_and,or_false]
  omega

theorem Indexed.reverse (h : Indexed T (Before X Y) u) (ht : T.card = 16) :
    Indexed T (Before (-X) (-Y)) (fun i => u (15-i)) := by
  refine ⟨fun i _ => h.inside (15-i) (by omega),?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,he⟩ := h.onto _ ha
    exact ⟨15-i,by omega,(congrArg u (show 15-(15-i) = i by omega)).trans he⟩
  intro i hi j hj
  have he := h.order (15-j) (by omega) (15-i) (by omega)
  simp only [Before,Pi.neg_apply,neg_lt_neg_iff,neg_inj] at he ⊢
  rw [eq_comm,he]
  omega

theorem saturated_route [DecidableEq α] (ht : T.card = 16) (hx : Twice T X)
    (hy : Twice T Y) (h : Indexed T (Before X Y) u)
    (hr : Sortable T (Before Y X) (Before X Y) 4 j)
    (hz : ∀ a b, Y a = Y b → (Z a < Z b ↔ X b < X a)) :
    ∃ r < ends, Indexed T (Before Y Z) (fun i => u (route terms r i)) := by
  obtain ⟨r,hr,hv⟩ := saturated ht hx hy h hr
  exact ⟨r,hr,hv.flip_ties ht hy hz⟩

theorem no_three_saturated [DecidableEq α] {a b c : ℕ} (ht : T.card = 16)
    (hi : Separates T X Y) (hx : Twice T X) (hy : Twice T Y) (hz : Twice T (X+Y))
    (h₁ : Sortable T (Before (X+Y) X) (Before X (X+Y)) 4 a)
    (h₂ : Sortable T (Before Y (X+Y)) (Before (X+Y) Y) 4 b)
    (h₃ : Sortable T (Before (-X) Y) (Before Y (-X)) 4 c) : False := by
  have hf : Separates T X (X+Y) := by
    intro p hp q hq he hg
    simp only [Pi.add_apply,he,add_right_inj] at hg
    exact hi _ hp _ hq he hg
  obtain ⟨v,hv⟩ := hf.indexed (card_pos.mp (by omega))
  obtain ⟨r,hr,hu⟩ := saturated_route (Z := Y) ht hx hz hv h₁ (by
    intro p q he
    simp only [Pi.add_apply] at he
    constructor <;> intro hh <;> linarith)
  obtain ⟨s,hs,hw⟩ := saturated_route (Z := -X) ht hz hy hu h₂ (by
    intro p q he
    simp only [Pi.add_apply,Pi.neg_apply,he,neg_lt_neg_iff,add_lt_add_iff_right])
  obtain ⟨t,ht',he⟩ := saturated_route (Z := -(X+Y)) ht hy hx.neg hw h₃ (by
    intro p q he
    simp only [Pi.neg_apply,neg_inj] at he
    simp only [Pi.neg_apply,Pi.add_apply,he,neg_lt_neg_iff,add_lt_add_iff_left])
  apply free r hr s hs t ht'
  intro i hi
  exact hv.inject (ht.symm ▸ digit_lt _ _) (show 15-i < T.card by omega)
    (he.unique (hv.reverse ht) (show i < T.card by omega))

end Orchard.Wiring

#print axioms Orchard.Wiring.saturated_route
#print axioms Orchard.Wiring.no_three_saturated
