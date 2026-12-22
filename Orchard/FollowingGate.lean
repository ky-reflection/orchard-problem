import Orchard.FrozenRuns

/-!
# The last outer turn needs a following good sector

Crossing the final side of an outer triangle is needed only to
reach another good outer triangle. A nontriangle at the third turn
therefore has the same eligibility test as at the first turn.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x : Point} {l : Set Point}

def FollowingOuter (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ x ∈ sides S A, x ≠ p → x ∈ l → Good S (flip A x) →
    ∀ y ∈ sides S A, y ≠ p → y ≠ x → ∀ u, Regular S x y u →
      let C := flip (flip A x) u
      Good S C ∧ ∀ z ∈ sides S C, z ≠ u → z ≠ y → ∀ t, Regular S u z t →
        Good S (flip (flip C z) t) → Tri S (flip C z)

def FollowingTurn (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  RightTri S A p l ∧ RightTri S (flip A p) p l ∧ FollowingOuter S A p l

def FollowingGate (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  Good S A ∧ Good S (flip A p) ∧ (Ready S A p l → FollowingTurn S A p l)

def followingLoadAt (S : Finset Point) (p : Point) : ℕ := directionPrice FollowingGate S p

def blockedFollowing (S : Finset Point) :=
  (eligible S ∪ otherSide S (eligible S)) ∪
    (predecessors S (enteringGood S (failed S 0)) ∪
      predecessors S (predecessors S (eligible S)))

theorem following_outer (hs : Spans S) (hf : (A,p,x) ∈ flags S)
    (hn : (A,p,x) ∉ blockedFollowing S) : FollowingOuter S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  intro a ha hap hal hGood b hb hbp hba u hu
  have he := ht.same hs hp hx hpx ha hap hal
  subst a
  let B := flip A x
  let C := flip B u
  have hB : Tri S B := hGood.1
  have hxu := ht.rotate hx hb hu
  have hf' : (B,x,u) ∈ flags S := mem_flags.mpr ⟨hB,flip_side hx,hxu,hu.pr⟩
  have hpass : Pass S (A,p,x) (B,x,u) :=
    ⟨rfl,rfl,b,⟨ht,hp,hx,hb,hpx,hbp.symm,hba.symm⟩,hu⟩
  have hC : Good S C := by
    by_contra he
    have hm : C ∈ failed S 0 := mem_filter.mpr ⟨flip_chamber hxu,he⟩
    have hh : (B,x,u) ∈ enteringGood S (failed S 0) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hf',hm⟩,hGood⟩
    exact hn (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨hf,_,hh,hpass⟩)))
  refine ⟨hC,?_⟩
  intro z hz hzu hzb t hr hg
  have hf'' : (C,u,z) ∈ flags S := mem_flags.mpr ⟨hC.1,flip_side hxu,hz,hzu.symm⟩
  have hpass' := next_turn hB (flip_side hx) hxu hu hC hz hzu hzb
  apply crossing_tri hs hf''
  intro hh
  have hh' : (B,x,u) ∈ predecessors S (eligible S) := mem_filter.mpr
    ⟨hf',_,mem_filter.mpr ⟨mem_filter.mpr ⟨hh,hC⟩,t,hr,hg⟩,hpass'⟩
  exact hn (mem_union_right _ (mem_union_right _
    (mem_filter.mpr ⟨hf,_,hh',hpass⟩)))

theorem following_gate_of_open (hs : Spans S) (hf : (A,p,x) ∈ flags S) (ha : Good S A)
    (hb : Good S (flip A p)) (hn : (A,p,x) ∉ blockedFollowing S) :
    FollowingGate S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  obtain ⟨t,hr⟩ := Regular.third (sides_subset _ _ hp) (sides_subset _ _ hx)
    hpx (ha.2 _ hp _ hx hpx)
  refine ⟨ha,hb,fun hrdy => ⟨?_,?_,following_outer hs hf hn⟩⟩
  · intro a hm hap hal
    rw [ht.same hs hp hx hpx hm hap hal]
    apply crossing_tri hs hf
    intro h
    exact hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨h,ha⟩,t,hr,(hrdy x hx hpx.symm (right_mem_line _ _) t hr).1⟩)))
  · intro a hm hap hal
    have ht' := ht.rotate hp hx hr
    have he := line_unique (l := line p x) ⟨p,x,hpx,rfl⟩ (left_mem_line _ _)
      (show t ∈ line p x from hr.col) hr.pr
    rw [he] at hal
    rw [hb.1.same hs (flip_side hp) ht' hr.pr hm hap hal]
    have hf' : (flip A p,p,t) ∈ flags S := mem_flags.mpr ⟨hb.1,flip_side hp,ht',hr.pr⟩
    apply crossing_tri hs hf'
    intro h
    have hg : Good S (flip (flip (flip A p) t) x) := by
      rw [flip_comm _ t x,flip_comm A p x,flip_comm (flip A x) p t]
      exact (hrdy x hx hpx.symm (right_mem_line _ _) t hr).2
    exact hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf,t,hr,
      mem_filter.mpr ⟨mem_filter.mpr ⟨h,hb⟩,x,hr.swap_last,hg⟩⟩)))

theorem following_bound (S : Finset Point) :
    (blockedFollowing S).card + 3 * (discarded S).card ≤ 6 * freeSides S + 2 * exits S := by
  let T := enteringGood S (nontriangles S)
  let U := enteringGood S (failed S 0)
  have ht : T.card ≤ 2 * freeSides S := enteringGood_sum _ _
  have hu : U.card ≤ 2 * exits S := enteringGood_le _
  have hd : (discarded S).card + (eligible S).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := otherSide_le S (eligible S)
  have := predecessors_le S U
  have := predecessors_le S (eligible S)
  have := predecessors_le S (predecessors S (eligible S))
  have := card_union_le (eligible S) (otherSide S (eligible S))
  have := card_union_le (predecessors S U) (predecessors S (predecessors S (eligible S)))
  have hh : (blockedFollowing S).card ≤ (eligible S ∪ otherSide S (eligible S)).card +
      (predecessors S U ∪ predecessors S (predecessors S (eligible S))).card := card_union_le _ _
  omega

theorem following_total (hs : Spans S) :
    (∑ p ∈ S, followingLoadAt S p) + 3 * (discarded S).card ≤
      2 * badCorners S + 6 * (broken S 0).card + 4 * exits S + 6 * freeSides S := by
  have hh : (∑ p ∈ S, followingLoadAt S p) ≤
      2 * (cost S 0 + exits S) + (blockedFollowing S).card :=
    bill_total (P := FollowingGate S) (T := blockedFollowing S)
      (fun hf => following_gate_of_open hs hf)
  have := cost_eq hs 0
  have := following_bound S
  omega

theorem FollowingOuter.antipode (h : FollowingOuter S A p l) (ha : Tri S A) :
    FollowingOuter S (S \ A) p l := by
  intro x hx he hm hd y hy hp' hne u hu
  rw [antipode_sides ha.1] at hx hy
  have hd' : Good S (flip A x) := by
    rwa [antipode_flip A hu.p_mem,good_antipode (flip_chamber hx)] at hd
  obtain ⟨hg,ht⟩ := h x hx he hm hd' y hy hp' hne u hu
  dsimp only
  rw [antipode_flip _ hu.p_mem,antipode_flip _ hu.r_mem]
  refine ⟨hg.antipode,?_⟩
  intro z hz hu' hy' t hr hg'
  rw [antipode_sides hg.1.1] at hz
  rw [antipode_flip _ hr.q_mem,antipode_flip _ hr.r_mem] at hg'
  rw [antipode_flip _ hr.q_mem]
  have he' := hg'.antipode
  rw [double_antipode (hg.1.across_pair (flip_side (ha.rotate hx hy hu)) hz hr).1] at he'
  exact (ht _ hz hu' hy' _ hr he').antipode

theorem FollowingGate.antipode (h : FollowingGate S A p l) (hp : p ∈ S) :
    FollowingGate S (S \ A) p l := by
  obtain ⟨hg,hb,hr⟩ := h
  rw [FollowingGate,antipode_flip _ hp]
  refine ⟨hg.antipode,hb.antipode,fun h => ?_⟩
  have ht := h.antipode (antipode_chamber hg.1.1) hp
  rw [double_antipode hg.1.1] at ht
  obtain ⟨hf,hf',ho⟩ := hr ht
  rw [FollowingTurn,antipode_flip _ hp]
  exact ⟨hf.antipode hg.1.1,hf'.antipode hb.1.1,ho.antipode hg.1⟩

theorem following_symmetric : SymmetricTest FollowingGate := by
  intro S A p ha hp l
  refine ⟨fun h => ?_,fun h => h.antipode hp⟩
  have h' := h.antipode hp
  rwa [double_antipode ha] at h'

end Orchard.Dual

#print axioms Orchard.Dual.following_gate_of_open
#print axioms Orchard.Dual.following_total
#print axioms Orchard.Dual.following_symmetric
