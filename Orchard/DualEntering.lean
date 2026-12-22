import Orchard.DualFlags

/-!
# How many ordered triangles can reach a marked side?

There are at most two choices for the previous central side. A turn
across the central side, keeping the same endpoint, is reversible.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

def arrivals (S B : Finset Point) (x : Point) : Finset Mark :=
  if Tri S (flip B x) then
    ((sides S (flip B x)).erase x).image fun p => (flip B x,p,x)
  else ∅

def otherSide (S : Finset Point) (T : Finset Mark) :=
  (flags S).filter fun f => ∃ t, Regular S f.2.1 f.2.2 t ∧ (flip f.1 f.2.1,f.2.1,t) ∈ T

variable {S A B : Finset Point} {p x : Point} {T : Finset Mark}

theorem arrivals_le (hx : x ∈ sides S B) : (arrivals S B x).card ≤ 2 := by
  unfold arrivals
  split
  · next ht =>
      apply card_image_le.trans
      rw [card_erase_of_mem (flip_side hx),ht.2]
  · simp

theorem entering_le (S : Finset Point) (T : Finset (Finset Point)) :
    (entering S T).card ≤ 2 * ∑ B ∈ T, (sides S B).card := by
  have hs : entering S T ⊆ T.biUnion fun B => (sides S B).biUnion (arrivals S B) := by
    rintro ⟨A,p,x⟩ h
    obtain ⟨hf,hb⟩ := mem_filter.mp h
    obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
    refine mem_biUnion.mpr ⟨flip A x,hb,mem_biUnion.mpr ⟨x,flip_side hx,?_⟩⟩
    rw [arrivals,flip_flip,ite_eq_left ht]
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨hpx,hp⟩,rfl⟩
  rw [mul_sum]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro B _
  rw [mul_comm,← sum_const_nat (s := sides S B) (f := fun _ => 2) (fun _ _ => rfl)]
  exact card_biUnion_le.trans (sum_le_sum fun _ hx => arrivals_le hx)

theorem otherSide_le (S : Finset Point) (T : Finset Mark) :
    (otherSide S T).card ≤ T.card := by
  have hall (f : Mark) : ∃ t, f ∈ otherSide S T →
      Regular S f.2.1 f.2.2 t ∧ (flip f.1 f.2.1,f.2.1,t) ∈ T := by
    by_cases hf : f ∈ otherSide S T
    · obtain ⟨t,hr,hm⟩ := (mem_filter.mp hf).2
      exact ⟨t,fun _ => ⟨hr,hm⟩⟩
    exact ⟨f.2.1,fun h => (hf h).elim⟩
  let k := fun f : Mark => Classical.choose (hall f)
  apply card_le_card_of_injOn (fun f : Mark => (flip f.1 f.2.1,f.2.1,k f))
  · exact fun f hf => (Classical.choose_spec (hall f) hf).2
  rintro ⟨A,p,x⟩ hf ⟨B,q,y⟩ hg he
  simp only [Prod.mk.injEq] at he
  obtain ⟨he,rfl,hk⟩ := he
  have hAB := congrArg (fun D => flip D p) he
  simp only [flip_flip] at hAB
  subst B
  have hx : Regular S p x (k (A,p,x)) := (Classical.choose_spec (hall _) hf).1
  have hy : Regular S p y (k (A,p,y)) := (Classical.choose_spec (hall _) hg).1
  rw [hk] at hx
  rw [hx.swap_last.unique hy.swap_last]

def blocked (S : Finset Point) :=
  let T := entering S (nontriangles S)
  (T ∪ otherSide S T) ∪
    (predecessors S (entering S (failed S 0)) ∪ predecessors S (predecessors S T))

theorem blocked_le (S : Finset Point) :
    (blocked S).card ≤ 6 * badCorners S + 2 * cost S 0 := by
  let T := entering S (nontriangles S)
  let U := entering S (failed S 0)
  have h₁ : T.card ≤ 2 * badCorners S := entering_le _ _
  have h₂ : U.card ≤ 2 * cost S 0 := entering_le _ _
  have := otherSide_le S T
  have := predecessors_le S U
  have := predecessors_le S T
  have := predecessors_le S (predecessors S T)
  have := card_union_le T (otherSide S T)
  have := card_union_le (predecessors S U) (predecessors S (predecessors S T))
  have hu : (blocked S).card ≤ (T ∪ otherSide S T).card +
      (predecessors S U ∪ predecessors S (predecessors S T)).card := card_union_le _ _
  omega

end Orchard.Dual

#print axioms Orchard.Dual.entering_le
#print axioms Orchard.Dual.otherSide_le
#print axioms Orchard.Dual.blocked_le
