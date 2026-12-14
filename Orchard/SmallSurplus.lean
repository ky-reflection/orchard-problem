import Orchard.KMGraphBound

/-!
# Ordinary graph with three extra edges

At 18/47 and 20/59 there are at most three nonleaves. With one
nonleaf its degree is seven, with two the degrees are five and
three, and with three all degrees are three. The number of edges
among the nonleaves distinguishes one, two and four cases respectively.
We keep track of all vertices belonging to isolated ordinary edges.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small

structure Surplus (S : Finset Point) : Prop where
  even : S.card % 2 = 0
  large : 18 ≤ S.card
  size : 2 * defects S = S.card + 6

def hubs (S : Finset Point) := S \ leaves S

/-- Both endpoints belong to this set for each isolated ordinary edge. -/
def matchedLeaves (S : Finset Point) :=
  (leaves S).filter fun p => ∃ q ∈ leaves S, (p,q) ∈ defectPairs S

variable {S : Finset Point} {p q : Point}

theorem surplus_18 (hn : S.card = 18) (ht : 47 ≤ triples S) : Surplus S := by
  have hu := upper_18_47 hn
  have he := pair_equation S
  rw [hn] at he
  exact ⟨by omega, by omega, by omega⟩

theorem surplus_20 (hn : S.card = 20) (ht : 59 ≤ triples S) : Surplus S := by
  have hu := upper_20_59 hn
  have he := pair_equation S
  rw [hn] at he
  exact ⟨by omega, by omega, by omega⟩

theorem matched_leaf_count (S : Finset Point) :
    (matchedLeaves S).card = 2 * internalDefects S (leaves S) := by
  rw [← card_defectBlock_self]
  symm
  apply card_bij (fun x _ => x.1)
  · intro x hx
    obtain ⟨he,h₁,h₂⟩ := mem_defectBlock.mp hx
    exact mem_filter.mpr ⟨h₁,x.2,h₂,he⟩
  · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr (e : p = r)
    subst r
    obtain ⟨h₁,hp,_⟩ := mem_defectBlock.mp hp
    have hs : p ∈ S := (mem_filter.mp hp).1
    have hc : (defectNeighbors S p).card = 1 := (mem_filter.mp hp).2
    have hq := (mem_defectNeighbors hs).mpr h₁
    have he := (mem_defectNeighbors hs).mpr (mem_defectBlock.mp hr).1
    obtain ⟨x,hx⟩ := card_eq_one.mp hc
    rw [hx,mem_singleton] at hq he
    exact Prod.ext rfl (hq.trans he.symm)
  · intro p hp
    obtain ⟨hp,q,hq,h⟩ := mem_filter.mp hp
    exact ⟨(p,q),mem_defectBlock.mpr ⟨h,hp,hq⟩,rfl⟩

theorem matched_leaf_partner (hp : p ∈ matchedLeaves S) :
    ∃ q ∈ matchedLeaves S, (p,q) ∈ defectPairs S := by
  obtain ⟨hp,q,hq,h⟩ := mem_filter.mp hp
  exact ⟨q,mem_filter.mpr ⟨hq,p,hp,defectPairs_symm h⟩,h⟩

theorem leaf_unique (hp : p ∈ leaves S) (hq : (p,q) ∈ defectPairs S)
    {r : Point} (hr : (p,r) ∈ defectPairs S) : q = r := by
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have h₁ := (mem_defectNeighbors hp).mpr hq
  have h₂ := (mem_defectNeighbors hp).mpr hr
  rw [hz,mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

namespace Surplus
variable (h : Surplus S)
include h

theorem small : highLines S = ∅ := even_no_high h.even h.size.le

theorem hub_cap : (hubs S).card ≤ 3 := by
  have := even_degree_bound h.even
  have := h.size
  unfold hubs
  omega

theorem hub_degree (hp : p ∈ hubs S) :
    3 ≤ defectDegree S p ∧ defectDegree S p ≤ 7 ∧ defectDegree S p % 2 = 1 := by
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  have hne : defectDegree S p ≠ 1 := fun e => hp' (mem_filter.mpr ⟨hp,e⟩)
  have := even_degree_cap h.even hp
  have := degree_parity hp
  have := h.even
  have := h.large
  have := h.size
  omega

theorem hub_total : ∑ p ∈ hubs S, defectDegree S p = (hubs S).card + 6 := by
  have hs : leaves S ⊆ S := filter_subset _ _
  have he := sum_sdiff hs (f := defectDegree S)
  have hl : ∑ p ∈ leaves S, defectDegree S p = (leaves S).card * 1 :=
    sum_const_nat fun _ hp => (mem_filter.mp hp).2
  rw [hl, sum_defectDegree,h.size] at he
  have := card_sdiff_add_card_eq_card hs
  unfold hubs
  omega

theorem edge_totals :
    2 * internalDefects S (hubs S) + cut S (leaves S) = (hubs S).card + 6 ∧
    (matchedLeaves S).card + 2 * (hubs S).card + 6 =
      S.card + 2 * internalDefects S (hubs S) := by
  have hs : leaves S ⊆ S := filter_subset _ _
  have he := h.hub_total
  rw [sum_degree_cut (show hubs S ⊆ S from sdiff_subset),hubs,cut_compl hs] at he
  have hd := defects_cut hs
  have := h.size
  rw [matched_leaf_count]
  unfold hubs
  omega

theorem many_matched : (matchedLeaves S).card + 12 ≥ S.card := by
  have := h.edge_totals.2
  have := h.hub_cap
  omega

theorem graph_cases :
    ((hubs S).card = 1 ∧ internalDefects S (hubs S) = 0 ∧
      ∀ p ∈ hubs S, defectDegree S p = 7) ∨
    ((hubs S).card = 2 ∧ internalDefects S (hubs S) ≤ 1 ∧
      ∃ p q, p ≠ q ∧ hubs S = {p,q} ∧ defectDegree S p = 5 ∧ defectDegree S q = 3) ∨
    ((hubs S).card = 3 ∧ internalDefects S (hubs S) ≤ 3 ∧
      ∀ p ∈ hubs S, defectDegree S p = 3) := by
  have hs : defectBlock S (hubs S) (hubs S) ⊆ (hubs S).offDiag := fun _ hx => by
    obtain ⟨hd,h₁,h₂⟩ := mem_defectBlock.mp hx
    exact mem_offDiag.mpr ⟨h₁,h₂,(mem_defectPairs.mp hd).2.2.1⟩
  have hbound := card_le_card hs
  rw [card_defectBlock_self,offDiag_card] at hbound
  have ht := h.hub_total
  have := h.hub_cap
  by_cases h₀ : (hubs S).card = 0
  · simp [card_eq_zero.mp h₀] at ht
  by_cases h₁ : (hubs S).card = 1
  · rw [h₁] at hbound
    refine .inl ⟨h₁,by omega,?_⟩
    obtain ⟨p,hp⟩ := card_eq_one.mp h₁
    simp [hp] at ht ⊢
    exact ht
  by_cases h₂ : (hubs S).card = 2
  · rw [h₂] at hbound
    refine .inr (.inl ⟨h₂,by omega,?_⟩)
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp h₂
    have hd := h.hub_degree (p := p) (by rw [he]; simp)
    have hd' := h.hub_degree (p := q) (by rw [he]; simp)
    rw [h₂,he,sum_insert (by simp [hpq]),sum_singleton] at ht
    by_cases hp : defectDegree S p = 5
    · exact ⟨p,q,hpq,he,hp,by omega⟩
    exact ⟨q,p,hpq.symm,he.trans (pair_comm _ _),by omega,by omega⟩
  have h₃ : (hubs S).card = 3 := by omega
  rw [h₃] at hbound
  refine .inr (.inr ⟨h₃,by omega,?_⟩)
  intro p hp
  have hlow : ∑ _ ∈ (hubs S).erase p, 3 ≤ ∑ q ∈ (hubs S).erase p, defectDegree S q :=
    sum_le_sum fun _ hq => (h.hub_degree (mem_erase.mp hq).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem hp,h₃] at hlow
  have := sum_erase_add _ (defectDegree S) hp
  have := h.hub_degree hp
  omega

end Surplus
end Orchard.Small

#print axioms Orchard.Small.matched_leaf_count
#print axioms Orchard.Small.Surplus.graph_cases
#print axioms Orchard.Small.Surplus.edge_totals
