import Orchard.SmallSurplus

/-!
# Three leaf directions for the candidates with three extra edges

At either size, start at any endpoint p of an isolated ordinary edge.
Among the other isolated edges there is an endpoint q for which the
third point on pq is also a leaf. An axis through these three points
has three distinct singleton partners in the finite grid.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small

variable {S : Finset Point} {p q r x y z : Point} {l : Set Point}

theorem hub_ne_leaf (hr : r ∈ hubs S) (hp : p ∈ leaves S) : r ≠ p :=
  fun e => (mem_sdiff.mp hr).2 (e.symm ▸ hp)

theorem leaf_pair_triple (hp : p ∈ leaves S) (hq : q ∈ S)
    (hpq : p ≠ q) (hx : (p,x) ∈ defectPairs S) (hqx : q ≠ x) :
    line p q ∈ tripleLines S := by
  by_contra he
  have hf : (pointsOn S (line p q)).card ≠ 3 :=
    fun h => he (mem_tripleLines.mpr ⟨⟨_,_,hpq,rfl⟩,h⟩)
  exact hqx (leaf_unique hp (mem_defectPairs.mpr ⟨(mem_filter.mp hp).1,hq,hpq,hf⟩) hx)

theorem leaf_partner (hp : p ∈ leaves S) : ∃ x, (p,x) ∈ defectPairs S := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (defectNeighbors S p).card by
    change 0 < defectDegree S p
    omega)
  exact ⟨x,(mem_defectNeighbors hp).mp hx⟩

theorem triple_avoids_partner (hl : l ∈ tripleLines S) (hp : p ∈ l)
    (hx : (p,x) ∈ defectPairs S) : x ∈ S ∧ x ∉ l := by
  obtain ⟨_,hxs,hpx,he⟩ := mem_defectPairs.mp hx
  exact ⟨hxs,fun h => he (line_unique (mem_tripleLines.mp hl).1 hp h hpx ▸
    (mem_tripleLines.mp hl).2)⟩

theorem third_point (hl : line p q ∈ tripleLines S) :
    ∃ r ∈ pointsOn S (line p q), r ≠ p ∧ r ≠ q := by
  have hc := (mem_tripleLines.mp hl).2
  have hs : ¬ pointsOn S (line p q) ⊆ {p,q} := fun h =>
    (show ¬ (pointsOn S (line p q)).card ≤ 2 by omega) ((card_le_card h).trans card_le_two)
  obtain ⟨r,hr,hne⟩ := not_subset.mp hs
  rw [mem_insert,mem_singleton,not_or] at hne
  exact ⟨r,hr,hne⟩

theorem third_unique (hl : l ∈ tripleLines S)
    (hp : p ∈ pointsOn S l) (hq : q ∈ pointsOn S l) (hpq : p ≠ q)
    (hx : x ∈ pointsOn S l) (hy : y ∈ pointsOn S l)
    (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) : x = y := by
  have hs : ({x,p,q} : Finset Point) ⊆ pointsOn S l :=
    insert_subset hx (insert_subset hp (singleton_subset_iff.mpr hq))
  have he := eq_of_subset_of_card_le hs (by
    rw [(mem_tripleLines.mp hl).2]; simp [hxp,hxq,hpq])
  rw [← he,mem_insert,mem_insert,mem_singleton] at hy
  exact (hy.resolve_right (not_or.mpr ⟨hyp,hyq⟩)).symm

theorem Surplus.leaf_axes (h : Surplus S) (hp : p ∈ matchedLeaves S) :
    ∃ q ∈ matchedLeaves S, p ≠ q ∧ line p q ∈ tripleLines S ∧
      pointsOn S (line p q) ⊆ leaves S := by
  obtain ⟨x,hx,hpx⟩ := matched_leaf_partner hp
  have hxp := (mem_defectPairs.mp hpx).2.2.1.symm
  let T := ((matchedLeaves S).erase p).erase x
  have hc : (hubs S).card < T.card := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxp,hx⟩),card_erase_of_mem hp]
    have := h.hub_cap
    have := h.many_matched
    have := h.large
    omega
  have hpl := (mem_filter.mp hp).1
  have hq (q : Point) (hq : q ∈ T) : q ∈ matchedLeaves S ∧ p ≠ q ∧ line p q ∈ tripleLines S := by
    obtain ⟨hqx,hq⟩ := mem_erase.mp hq
    obtain ⟨hqp,hq⟩ := mem_erase.mp hq
    exact ⟨hq,hqp.symm,leaf_pair_triple hpl (mem_filter.mp (mem_filter.mp hq).1).1 hqp.symm hpx hqx⟩
  by_contra! hn
  have hf (q : Point) (h : q ∈ T) : ∃ r ∈ hubs S, r ∈ line p q := by
    obtain ⟨hq,hne,hl⟩ := hq q h
    obtain ⟨r,hr,he⟩ := not_subset.mp (hn q hq hne hl)
    obtain ⟨hrs,hrl⟩ := mem_pointsOn.mp hr
    exact ⟨r,mem_sdiff.mpr ⟨hrs,he⟩,hrl⟩
  choose g hg he using hf
  apply hc.not_ge
  apply card_le_card_of_injOn (fun q => if e : q ∈ T then g q e else p)
  · intro q h
    simp only [dite_eq_left (show q ∈ T from h)]
    exact hg q h
  intro q hq' t ht' eq
  simp only [dite_eq_left (show q ∈ T from hq'),dite_eq_left (show t ∈ T from ht')] at eq
  obtain ⟨hq₀,hpq,hl⟩ := hq q hq'
  obtain ⟨ht₀,hpt,hk⟩ := hq t ht'
  have hr := hg _ hq'
  have hrq := he _ hq'
  have hrt : g q hq' ∈ line p t := eq.symm ▸ he _ ht'
  have hrp := hub_ne_leaf hr hpl
  have he₁ := line_unique (mem_tripleLines.mp hl).1 (left_mem_line _ _) hrq hrp.symm
  have he₂ := line_unique (mem_tripleLines.mp hk).1 (left_mem_line _ _) hrt hrp.symm
  have htl := (he₂.trans he₁.symm) ▸ right_mem_line p t
  have hql := (mem_filter.mp hq₀).1
  have htl' := (mem_filter.mp ht₀).1
  exact third_unique hl (mem_pointsOn.mpr ⟨(mem_filter.mp hpl).1,left_mem_line _ _⟩)
    (mem_pointsOn.mpr ⟨(mem_sdiff.mp hr).1,hrq⟩) hrp.symm
    (mem_pointsOn.mpr ⟨(mem_filter.mp hql).1,right_mem_line _ _⟩)
    (mem_pointsOn.mpr ⟨(mem_filter.mp htl').1,htl⟩)
    hpq.symm (hub_ne_leaf hr hql).symm hpt.symm (hub_ne_leaf hr htl').symm

structure LeafTriangle (S : Finset Point) (p q r x y z : Point) : Prop where
  first : p ∈ leaves S
  second : q ∈ leaves S
  third : r ∈ leaves S
  pq : p ≠ q
  rp : r ≠ p
  rq : r ≠ q
  axis : line p q ∈ tripleLines S
  on_axis : r ∈ line p q
  px : (p,x) ∈ defectPairs S
  qy : (q,y) ∈ defectPairs S
  rz : (r,z) ∈ defectPairs S
  xLeaf : x ∈ leaves S
  yLeaf : y ∈ leaves S
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

theorem Surplus.leaf_triangle (h : Surplus S) :
    ∃ p q r x y z, LeafTriangle S p q r x y z := by
  have := h.many_matched
  have := h.large
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (matchedLeaves S).card by omega)
  obtain ⟨q,hq,hpq,hl,hall⟩ := h.leaf_axes hp
  obtain ⟨r,hr,hrp,hrq⟩ := third_point hl
  obtain ⟨x,hx,hpx⟩ := matched_leaf_partner hp
  obtain ⟨y,hy,hqy⟩ := matched_leaf_partner hq
  obtain ⟨z,hrz⟩ := leaf_partner (hall hr)
  have hxl := (mem_filter.mp hx).1
  have hyl := (mem_filter.mp hy).1
  refine ⟨p,q,r,x,y,z,(mem_filter.mp hp).1,(mem_filter.mp hq).1,hall hr,hpq,hrp,hrq,hl,
    (mem_pointsOn.mp hr).2,hpx,hqy,hrz,hxl,hyl,?_,?_,?_⟩
  · intro he
    exact hpq (leaf_unique hxl (defectPairs_symm hpx) (he.symm ▸ defectPairs_symm hqy))
  · intro he
    exact hrp (leaf_unique hxl (he.symm ▸ defectPairs_symm hrz) (defectPairs_symm hpx))
  intro he
  exact hrq (leaf_unique hyl (he.symm ▸ defectPairs_symm hrz) (defectPairs_symm hqy))

end Orchard.Small

#print axioms Orchard.Small.Surplus.leaf_axes
#print axioms Orchard.Small.Surplus.leaf_triangle
