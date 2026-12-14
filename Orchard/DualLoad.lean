import Orchard.DualGates

/-!
# Charging both sides and both orders of a pivot

A side of a failed chamber counts twice, once in each order.
On the opposite chamber it is paid again only for a genuine exit.
Every remaining directional failure gives an ordered flag.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S : Finset Point} {p : Point}

def loadAt (S : Finset Point) (p : Point) : ℕ :=
  ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), gateLoad S A p

def exits (S : Finset Point) : ℕ := ∑ A ∈ failed S 0, (forward S A 0).card

def returns (S : Finset Point) (p : Point) :=
  (chambers S).filter fun A => p ∈ sides S A ∧ Good S A ∧ ¬Good S (flip A p)

def damaged (S A : Finset Point) (p : Point) :=
  S.filter fun x => (A,p,x) ∈ blocked S

theorem exits_le (h : Spans S) : exits S ≤ badCorners S + (broken S 0).card := by
  have ha : exits S + 2 * (broken S 0).card ≤ cost S 0 := by
    conv => lhs; rhs; rhs; rw [broken,card_eq_sum_ones,sum_filter]
    rw [exits,mul_sum,← sum_add_distrib,cost]
    apply sum_le_sum
    intro A hm
    by_cases ht : Tri S A
    · have hh := one_exit (mem_filter.mpr ⟨hm,ht⟩)
      rw [ite_eq_left ht,ht.2]
      omega
    · rw [ite_eq_right ht,mul_zero,add_zero]
      exact card_filter_le _ _
  rw [cost_eq h] at ha
  omega

theorem returns_le (S : Finset Point) :
    ∑ p ∈ S, (returns S p).card ≤ exits S := by
  have he : exits S = ∑ p ∈ S, ((failed S 0).filter fun A => p ∈ forward S A 0).card := by
    simp only [exits,card_eq_sum_ones,forward,sides,sum_filter,mem_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro A _
    simp [hp]
    split <;> simp_all
  rw [he]
  apply sum_le_sum
  intro p _
  apply card_le_card_of_injOn (fun A => flip A p)
  · intro A ha
    obtain ⟨hc,hp,hg,hn⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨flip_chamber hp,hn⟩,mem_filter.mpr ⟨flip_side hp,?_⟩⟩
    rw [flip_flip]
    exact fun hm => (mem_filter.mp hm).2 hg
  intro A _ B _ he'
  have heq := congrArg (fun D => flip D p) he'
  simpa only [flip_flip] using heq

theorem damaged_le (S : Finset Point) :
    ∑ p ∈ S, ∑ A ∈ chambers S, (damaged S A p).card ≤ (blocked S).card := by
  let T := (chambers S) ×ˢ S ×ˢ S
  have hs : (T.filter fun f => f ∈ blocked S) ⊆ blocked S := fun _ h => (mem_filter.mp h).2
  apply le_trans _ (card_le_card hs)
  rw [sum_comm]
  unfold damaged T
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  exact le_rfl

theorem loadAt_le (h : Spans S) (p : Point) :
    loadAt S p ≤ 2 * (errors S 0 p + (returns S p).card) +
      ∑ A ∈ chambers S, (damaged S A p).card := by
  have he : errors S 0 p = ((chambers S).filter fun A =>
      ¬Good S A ∧ p ∈ sides S A).card := by
    rw [errors,failed,filter_filter]
    rfl
  rw [loadAt,sum_filter,he,returns]
  conv => rhs; lhs; rhs; lhs; rw [card_eq_sum_ones,sum_filter]
  conv => rhs; lhs; rhs; rhs; rw [card_eq_sum_ones,sum_filter]
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  by_cases hp : p ∈ sides S A
  · rw [ite_eq_left hp,gateLoad]
    split
    · next hg =>
        apply le_trans _ (Nat.le_add_left _ _)
        apply card_le_card
        intro x hx
        obtain ⟨hx,hn⟩ := mem_filter.mp hx
        obtain ⟨hxp,hx⟩ := mem_erase.mp hx
        have hf : (A,p,x) ∈ flags S := mem_flags.mpr ⟨hg.1.1,hp,hx,hxp.symm⟩
        exact mem_filter.mpr ⟨sides_subset _ _ hx,by_contra fun hb =>
          hn (gate_of_open h hf hg.1 hg.2 hb)⟩
    · next hg =>
        by_cases hA : Good S A
        · have hB : ¬Good S (flip A p) := fun hB => hg ⟨hA,hB⟩
          simp [hA,hB,hp]
        · simp [hA,hp]
  rw [ite_eq_right hp]
  exact Nat.zero_le _

theorem load_sum (h : Spans S) :
    ∑ p ∈ S, loadAt S p ≤ 4 * cost S 0 + 8 * badCorners S + 2 * (broken S 0).card := by
  have hh := sum_le_sum (s := S) fun p _ => loadAt_le h p
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,count_errors] at hh
  have := damaged_le S
  have := returns_le S
  have := exits_le h
  have := blocked_le S
  omega

end Orchard.Dual

#print axioms Orchard.Dual.returns_le
#print axioms Orchard.Dual.damaged_le
#print axioms Orchard.Dual.loadAt_le
#print axioms Orchard.Dual.load_sum
