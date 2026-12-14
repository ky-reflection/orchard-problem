import Orchard.GridCode
import triples.orchard_fibre

/-!
# Summing a family of grid pencils

The earlier branch of the fibre scan retains one site per occupied
interval. Later sizes use the weaker bound obtained by dropping this
nonnegative term.
-/

noncomputable section
open scoped Classical
open Finset OrchardPencil OrchardLosses

namespace Orchard

def GridTotal (h k t T : ℤ) : Prop :=
  ∃ (L : List ℤ) (r : ℤ), 0 ≤ r ∧ r ≤ 3*k ∧ T ≤ (L.length:ℤ)+r ∧
    2*total L id+r ≤ k*h ∧ Bins L (3*k) t

namespace GridTotal

variable {h k k' t T T' : ℤ}

theorem empty (h t : ℤ) : GridTotal h 0 t 0 := by
  refine ⟨[],0,le_rfl,by omega,by simp,by simp [total],?_⟩
  exact ⟨by simp,fun _ _ _ => by simp [atCost,total]⟩

theorem none (h t : ℤ) (hh : 0 ≤ h) : GridTotal h 1 t 0 := by
  refine ⟨[],0,le_rfl,by omega,by simp,by simpa [total] using hh,?_⟩
  refine ⟨by simp,?_⟩
  intro i hi _
  simp only [atCost,total,List.map_nil,List.sum_nil,mul_one]
  omega

theorem mono (ht : T ≤ T') (hp : GridTotal h k t T') : GridTotal h k t T := by
  obtain ⟨L,r,hr,hr',hm,hc,hb⟩ := hp
  exact ⟨L,r,hr,hr',ht.trans hm,hc,hb⟩

theorem add (hp : GridTotal h k t T) (hp' : GridTotal h k' t T') :
    GridTotal h (k+k') t (T+T') := by
  obtain ⟨L,r,hr,hr',hm,hc,hb⟩ := hp
  obtain ⟨L',s,hs,hs',hm',hc',hb'⟩ := hp'
  refine ⟨L++L',r+s,by omega,by omega,?_,?_,?_,?_⟩
  · rw [List.length_append,Nat.cast_add]
    omega
  · simp only [total,List.map_append,List.sum_append,add_mul] at hc hc' ⊢
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hb.lower i hi
    exact hb'.lower i hi
  intro i hi ht
  have hh := add_le_add (hb.bin _ hi ht) (hb'.bin _ hi ht)
  rw [mul_add,add_mul]
  simpa only [atCost,total,List.map_append,List.sum_append] using hh

theorem family {α : Type*} (M : Finset α) (f : α → ℤ)
    (hs : ∀ x ∈ M, GridTotal h 1 t (f x)) :
    GridTotal h M.card t (∑ x ∈ M, f x) := by
  induction M using Finset.induction_on with
  | empty => simpa using empty h t
  | @insert a M ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,sum_insert ha,add_comm (f a)]
    exact (ih (fun x hx => hs _ (mem_insert_of_mem hx))).add (hs _ (mem_insert_self _ _))

theorem projection {w : OrchardFibre.Frame} (hp : GridTotal h w.k 5 T) :
    w.Projection h T := by
  obtain ⟨L,r,hr,hr',hm,hc,hb⟩ := hp
  unfold OrchardFibre.Frame.Projection
  split
  · exact ⟨L,r,hr',hm,hc,hb⟩
  exact ⟨L,by omega,by omega,hb⟩

theorem grid (hp : GridTotal h k t T) : Grid h k t T := by
  obtain ⟨L,r,hr,hr',hm,hc,hb⟩ := hp
  exact ⟨L,by omega,by omega,hb⟩

end GridTotal

theorem GridWalk.total {G α : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq α]
    {κ : G} {P : Finset G} {d : G → α} {t : ℕ}
    (p : GridWalk P d) (hc : CompletionClosed κ P) (hs : p.Separated κ)
    (hr : GridIntersections P d) (ht : 3*t ≤ P.card) :
    GridTotal P.card 1 t (gridDirections P d).card := by
  refine ⟨p.costs,p.last.card,Int.natCast_nonneg _,?_,p.marked_size.le,?_,?_⟩
  · have := p.intervals
    omega
  · rw [one_mul]
    exact p.cost_sum hc hs
  rw [mul_one]
  exact p.bins hr ht

end Orchard

#print axioms Orchard.GridTotal.family
#print axioms Orchard.GridTotal.projection
#print axioms Orchard.GridWalk.total
