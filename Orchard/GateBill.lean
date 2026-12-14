import Orchard.DualRefined

/-!
# A common accounting lemma for directional tests

Use any predicate on the oriented side and the line at the chosen
endpoint. Once both incident chambers are good, its failures must
inject into a specified set of ordered flags.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S : Finset Point}

abbrev Check := Finset Point → Point → Set Point → Prop

def bill (S : Finset Point) (P : Check) (p : Point) : ℕ :=
  ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A),
    if Good S A ∧ Good S (flip A p) then
      (((sides S A).erase p).filter fun x => ¬ P A p (line p x)).card
    else 2

def traceAt (T : Finset Mark) (S A : Finset Point) (p : Point) :=
  S.filter fun x => (A,p,x) ∈ T

theorem traceAt_le (S : Finset Point) (T : Finset Mark) :
    ∑ p ∈ S, ∑ A ∈ chambers S, (traceAt T S A p).card ≤ T.card := by
  let U := (chambers S) ×ˢ S ×ˢ S
  have hs : (U.filter fun f => f ∈ T) ⊆ T := fun _ h => (mem_filter.mp h).2
  apply le_trans _ (card_le_card hs)
  rw [sum_comm]
  unfold traceAt U
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  exact le_rfl

theorem bill_le {P : Check} {T : Finset Mark}
    (h : ∀ {A p x}, (A,p,x) ∈ flags S → Good S A → Good S (flip A p) →
      (A,p,x) ∉ T → P A p (line p x)) (p : Point) :
    bill S P p ≤ 2 * (errors S 0 p + (returns S p).card) +
      ∑ A ∈ chambers S, (traceAt T S A p).card := by
  have he : errors S 0 p = ((chambers S).filter fun A =>
      ¬Good S A ∧ p ∈ sides S A).card := by
    rw [errors,failed,filter_filter]
    rfl
  rw [bill,sum_filter,he,returns]
  conv => rhs; lhs; rhs; lhs; rw [card_eq_sum_ones,sum_filter]
  conv => rhs; lhs; rhs; rhs; rw [card_eq_sum_ones,sum_filter]
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  by_cases hp : p ∈ sides S A
  · rw [ite_eq_left hp]
    split
    · next hg =>
        apply le_trans _ (Nat.le_add_left _ _)
        apply card_le_card
        intro x hx
        obtain ⟨hx,hn⟩ := mem_filter.mp hx
        obtain ⟨hxp,hx⟩ := mem_erase.mp hx
        have hf : (A,p,x) ∈ flags S := mem_flags.mpr ⟨hg.1.1,hp,hx,hxp.symm⟩
        exact mem_filter.mpr ⟨sides_subset _ _ hx,by_contra fun hb =>
          hn (h hf hg.1 hg.2 hb)⟩
    · next hg =>
        by_cases hA : Good S A
        · have hB : ¬Good S (flip A p) := fun hB => hg ⟨hA,hB⟩
          simp [hA,hB,hp]
        · simp [hA,hp]
  rw [ite_eq_right hp]
  exact Nat.zero_le _

theorem bill_total {P : Check} {T : Finset Mark}
    (h : ∀ {A p x}, (A,p,x) ∈ flags S → Good S A → Good S (flip A p) →
      (A,p,x) ∉ T → P A p (line p x)) :
    ∑ p ∈ S, bill S P p ≤ 2 * (cost S 0 + exits S) + T.card := by
  have hh := sum_le_sum (s := S) fun p _ => bill_le h p
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,count_errors] at hh
  have := traceAt_le S T
  have := returns_le S
  omega

theorem refined_total (hs : Spans S) {P : Check}
    (h : ∀ {A p x}, (A,p,x) ∈ flags S → Good S A → Good S (flip A p) →
      (A,p,x) ∉ blockedRefined S → P A p (line p x)) :
    ∑ p ∈ S, bill S P p ≤ 12 * badCorners S + 10 * (broken S 0).card := by
  have := bill_total h
  have := blockedRefined_le S
  have := exits_le hs
  have := cost_eq hs 0
  omega

end Orchard.Dual

#print axioms Orchard.Dual.bill_total
#print axioms Orchard.Dual.refined_total
