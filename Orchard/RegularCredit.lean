import Orchard.RegularConflict
import Orchard.HotCredit

/-!
# Three units for a regular far corner

At a regular vertex, fix the exit support and the ray. The first
requesting sector has a nontriangular neighbour across the gap side.
If the other neighbour across that nontriangle is good, the request
was already refunded. Otherwise that other neighbour is the only
possible second requesting sector. The quadrilateral obstruction
excludes it.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A B : Finset Point} {p q x r : Point} {l : Set Point} {v : V}

def regularFees (S : Finset Point) (x : Point) (l : Set Point) :=
  (sideFees S x l).filter fun A => A ∉ refunded S ∧
    ∃ p q, line x p = l ∧ RegularRim S (flip A p) p q x ∧ ¬ Tri S (flip A p) ∧
      (sides S (flip A p)).card ≤ 4

theorem regular_touches (ha : A ∈ regularFees S x l) : Touches S A l := by
  obtain ⟨ha,_⟩ := mem_filter.mp ha
  obtain ⟨hm,_⟩ := mem_filter.mp ha
  obtain ⟨_,ht,hx,p,hp,hxp,rfl⟩ := mem_filter.mp hm
  exact ht.touches hx hp hxp

theorem regular_same_ray (hs : Spans S) (hn : maxLine S + 6 < S.card)
    (ha : A ∈ regularFees S x l) (hb : B ∈ regularFees S x l)
    (hA : Weak S A v) (hB : Weak S B v) (hz : ∀ t : Point, val t v = 0 ↔ t ∈ l) :
    A = B := by
  obtain ⟨ha,hn',p,q,rfl,h,ht,hd⟩ := mem_filter.mp ha
  obtain ⟨hb,_,u,s,he,k,_⟩ := mem_filter.mp hb
  obtain ⟨_,hbad,hg,_⟩ := mem_filter.mp ha
  obtain ⟨_,_,hg',_⟩ := mem_filter.mp hb
  have hf := h.side
  have hf' := k.side
  rw [flip_flip] at hf hf'
  obtain ⟨r,hr⟩ := h.regular
  have hr' := hr.swap.swap_last
  have he' : ∀ t : Point, val t v = 0 ↔ t ∈ line p r := by
    rw [← line_unique (l := line x p) ⟨x,p,hr.pq,rfl⟩ (right_mem_line _ _)
      (show r ∈ line x p from hr.col) hr.qr]
    exact hz
  by_cases hh : p ∈ B ↔ p ∈ A
  · exact (forced_bank hr' hf'.tri.1 hf.tri.1 hf'.first hf.first hB hA he' hh hg' hbad).symm
  let J := flip (flip A p) r
  have hj : ¬ Good S J := fun hgood => hn' (refund_of_turn hs hf hr hbad ht hgood)
  have hj' : Weak S J v :=
    (hA.flip ((hz _).mpr (right_mem_line _ _))).flip ((hz _).mpr hr.col)
  have hv : p ∈ B ↔ p ∈ J := by
    rw [show J = flip (flip A p) r from rfl,mem_flip hr.qr,mem_flip_self]
    tauto
  obtain ⟨hm,hx⟩ := hf.tri.across_pair hf.first hf.second hr
  have heq : B = J := forced_bank hr' hf'.tri.1 hm hf'.first hx hB hj' he' hv hg' hj
  have hu : u ∈ line x r := by
    have hu : u ∈ line x p := he ▸ right_mem_line x u
    rwa [← line_unique (l := line x p) ⟨x,p,hr.pq,rfl⟩
      (left_mem_line _ _) (show r ∈ line x p from hr.col) hr.pr]
  have hru : r ∈ sides S B := by rw [heq]; exact flip_side (h.next_side hr)
  have hua := hf'.tri.same hs hf'.first hru hr.pr hf'.second hf'.pq.symm hu
  subst u
  rw [heq,show J = flip (flip A p) r from rfl,flip_flip] at k
  exact (h.conflict k hs hn hr hd).elim

theorem regularFees_le (hs : Spans S) (hn : maxLine S + 6 < S.card)
    (hl : l ∈ tripleLines S) (hx : x ∈ pointsOn S l) : (regularFees S x l).card ≤ 2 := by
  obtain ⟨a,b,hr,rfl⟩ := named_triple hl hx
  let f := fun A : Finset Point => decide (Weak S A (cross a b))
  have hi : Set.InjOn f ↑(regularFees S x (line a b)) := by
    intro A ha B hb he
    have he' : Weak S A (cross a b) ↔ Weak S B (cross a b) := by
      simpa only [f,decide_eq_decide] using he
    by_cases hw : Weak S A (cross a b)
    · exact regular_same_ray hs hn ha hb hw (he'.mp hw) (fun _ => cross_zero)
    have hA := ((regular_touches ha).ray hs hr.pq).resolve_left hw
    have hB := ((regular_touches hb).ray hs hr.pq).resolve_left (mt he'.mpr hw)
    exact regular_same_ray hs hn ha hb hA hB (fun _ => by
      simp only [val_opposite,neg_eq_zero,cross_zero])
  have hc : (regularFees S x (line a b)).card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rwa [show (univ : Finset Bool).card = 2 by decide] at hc

theorem regular_payment (hs : Spans S) (ha : A ∈ hotRegular S) (hn : A ∉ refunded S) :
    ∃ x ∈ S, ∃ l ∈ frozenLines S x, A ∈ regularFees S x l := by
  obtain ⟨x,p,q,h,ht,hd,hbad⟩ := regular_rim_data ha
  have hf := h.side
  have hg := h.exit
  rw [flip_flip] at hf hg
  obtain ⟨r,hr⟩ := h.regular
  have hj : ¬ Good S (flip (flip A p) r) :=
    fun hgood => hn (refund_of_turn hs hf hr hbad ht hgood)
  have hm : line x p ∈ frozenLines S x := mem_filter.mpr
    ⟨mem_tripleLines.mpr ⟨⟨x,p,hf.pq,rfl⟩,hr.card⟩,left_mem_line _ _,
      side_frozen hs hf hr hbad hj⟩
  refine ⟨x,hr.p_mem,line x p,hm,mem_filter.mpr ⟨?_,hn,p,q,rfl,h,ht,hd⟩⟩
  refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨hf.tri.1,hf.tri,hf.first,p,hf.second,hf.pq,rfl⟩,hbad,hg,?_⟩
  intro t hm hne hl
  rw [hf.tri.same hs hf.first hf.second hf.pq hm hne.symm hl]
  exact ht

theorem regular_claim (hs : Spans S) (ha : A ∈ hotRegular S) (hn : A ∉ refunded S) :
    1 ≤ claimCount S (regularFees S) A := by
  obtain ⟨x,hx,l,hl,h⟩ := regular_payment hs ha hn
  unfold claimCount
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
  rw [ite_eq_left h]

theorem regular_credit (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    ∃ c : ArrangementRuns S, c.Witnessed ∧ 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 6 * ((hotRegular S).card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  have h : PaidTwice S (regularFees S) :=
    ⟨fun _ _ => filter_subset _ _,fun _ hl _ hx => regularFees_le hs hn hl hx⟩
  exact h.charged_witnessed hs (by omega) (hotRegular S) fun _ ha => regular_claim hs ha

end Orchard.Dual

#print axioms Orchard.Dual.regularFees_le
#print axioms Orchard.Dual.regular_credit
