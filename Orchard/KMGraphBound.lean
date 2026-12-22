import Orchard.KMParity

/-!
# No ordinary matching on 7 through 21 points without a high line

Every point exposes an unrelated pair of ordinary lines. If a line
has at most one unrelated line, the latter must have the same four
corners. At one shared corner, the four distinct axis endpoints would
need four distinct partner corners among only three available.

Together with the even degree bound this gives direct proofs excluding
48 triples on 18 real points and 60 triples on 20 real points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

variable {S : Finset Point} {l k : Set Point} {p u v x : Point}

theorem Matching.no_arc (h : Matching S) (hp : p ∈ S) (hl : l ∈ neighbours S p)
    (hk : k ∈ neighbours S p) (he : Arc S k l) : False := by
  obtain ⟨a,ha,hal⟩ := he
  have has := (mem_pointsOn.mp ha).1
  have ho : l ∈ ordinaryLines S := (mem_filter.mp hl).1
  have hf : k ∈ ordinaryLines S := (mem_filter.mp hk).1
  obtain ⟨a',ha',haa',rfl⟩ := matched_end hf ha
  obtain ⟨q,hq,hpq,hg,_⟩ := single_direction hp (h.perfect p hp)
  have hc := (mem_ordinaryLines.mp ho).2
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pointsOn S l).card by omega)
  obtain ⟨v,hv,huv,rfl⟩ := matched_end ho hu
  exact Frame.impossible (S := S) (u := u) (v := v) (p := p) (a := a) (b := a') (q := q)
    ⟨h,(mem_pointsOn.mp hu).1,hv,hp,has,ha',hq,huv,haa',hpq,ho,hf,hg,hl,hal,hk⟩

theorem Matching.other (h : Matching S) (hp : p ∈ exposedAt S l) :
    ∃ k ∈ unrelated S l, p ∈ exposedAt S k := by
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  have hc := h.perfect.row_eq h.three hp
  have he := card_erase_add_one hl
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((neighbours S p).erase l).card by omega)
  obtain ⟨hne,hk⟩ := mem_erase.mp hk
  exact ⟨k,mem_unrelated.mpr ⟨(mem_filter.mp hk).1,hne,
    h.no_arc hp hk hl,h.no_arc hp hl hk⟩,mem_filter.mpr ⟨hp,hk⟩⟩

theorem Matching.axis_corner (h : Matching S) (hl : l ∈ ordinaryLines S)
    (hp : p ∈ exposedAt S l) (hu : u ∈ pointsOn S l) :
    ∃ x ∈ (exposedAt S l).erase p, u ∈ line p x := by
  obtain ⟨v,hv,huv,rfl⟩ := matched_end hl hu
  obtain ⟨x,hx,hpx,he⟩ := h.perfect.column h.three (mem_pointsOn.mp hu).1 hv huv hl hp
  refine ⟨x,mem_erase.mpr ⟨hpx.symm,hx⟩,?_⟩
  rw [← area_eq_zero,← area_cycle,area_eq_zero]
  exact he

theorem Matching.no_four (h : Matching S) (hp : p ∈ S) (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hpx : p ≠ x) (hpu : p ≠ u) (hpv : p ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) (hu' : u ∈ line p x) (hv' : v ∈ line p x) :
    False := by
  have hs : ({p,x,u,v} : Finset Point) ⊆ pointsOn S (line p x) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_pointsOn]
    exact ⟨⟨hp,left_mem_line _ _⟩,⟨hx,right_mem_line _ _⟩,⟨hu,hu'⟩,hv,hv'⟩
  have hc := card_le_card hs
  have hd : ({p,x,u,v} : Finset Point).card = 4 := by
    simp [hpx,hpu,hpv,hxu,hxv,huv]
  rw [hd] at hc
  have hm : line p x ∈ highLines S := mem_highLines.mpr ⟨⟨_,_,hpx,rfl⟩,hc⟩
  simp [h.small] at hm

theorem Matching.corner_unique (h : Matching S) (hl : l ∈ ordinaryLines S)
    (hk : k ∈ ordinaryLines S) (hcorners : exposedAt S l = exposedAt S k) : l = k := by
  by_contra hne
  have h₄ := h.perfect.column_eq h.three hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (exposedAt S l).card by omega)
  have hp' : p ∈ exposedAt S k := hcorners ▸ hp
  let E := pointsOn S l ∪ pointsOn S k
  have hd : Disjoint (pointsOn S l) (pointsOn S k) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (h.perfect.unique (mem_pointsOn.mp hx).1 hl hk
      (mem_pointsOn.mp hx).2 (mem_pointsOn.mp hy).2)
  have hc : E.card = 4 := by
    rw [card_union_of_disjoint hd,(mem_ordinaryLines.mp hl).2,(mem_ordinaryLines.mp hk).2]
  have hs (u : Point) (hu : u ∈ E) : u ∈ S ∧ u ∉ exposedAt S l := by
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨hu,hu'⟩ := mem_pointsOn.mp hu
      exact ⟨hu,fun e => neighbour_avoids (mem_filter.mp e).2 hu'⟩
    obtain ⟨hu,hu'⟩ := mem_pointsOn.mp hu
    rw [hcorners]
    exact ⟨hu,fun e => neighbour_avoids (mem_filter.mp e).2 hu'⟩
  have hf (u : Point) (hu : u ∈ E) : ∃ x ∈ (exposedAt S l).erase p, u ∈ line p x := by
    rcases mem_union.mp hu with hu | hu
    · exact h.axis_corner hl hp hu
    rw [hcorners]
    exact h.axis_corner hk hp' hu
  choose g hg he using hf
  have hle : E.card ≤ ((exposedAt S l).erase p).card := by
    apply card_le_card_of_injOn (fun u => if hu : u ∈ E then g u hu else p)
    · intro u hu
      simp only [dite_eq_left (show u ∈ E from hu)]
      exact hg u hu
    intro u hu v hv huv
    simp only [dite_eq_left (show u ∈ E from hu),dite_eq_left (show v ∈ E from hv)] at huv
    obtain ⟨hx,hx'⟩ := mem_erase.mp (hg u hu)
    obtain ⟨hus,hue⟩ := hs u hu
    obtain ⟨hvs,hve⟩ := hs v hv
    by_contra hne'
    exact h.no_four (mem_filter.mp hp).1 (mem_filter.mp hx').1 hus hvs hx.symm
      (fun e => hue (e ▸ hp)) (fun e => hve (e ▸ hp))
      (fun e => hue (e ▸ hx')) (fun e => hve (e ▸ hx'))
      hne' (he _ hu) (huv.symm ▸ he _ hv)
  rw [hc,card_erase_of_mem hp,h₄] at hle
  omega

theorem Matching.two_unrelated (h : Matching S) (hl : l ∈ ordinaryLines S) :
    2 ≤ (unrelated S l).card := by
  have h₄ := h.perfect.column_eq h.three hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (exposedAt S l).card by omega)
  obtain ⟨k,hk,_⟩ := h.other hp
  obtain ⟨hk',hne,_⟩ := mem_unrelated.mp hk
  have h₄' := h.perfect.column_eq h.three hk'
  by_contra! hc
  have he : exposedAt S l ⊆ exposedAt S k := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := h.other hx
    have he : j = k := by
      by_contra e
      have := one_lt_card.mpr ⟨j,hj,k,hk,e⟩
      omega
    exact he ▸ hj'
  exact hne (h.corner_unique hl hk' (eq_of_subset_of_card_le he (by omega))).symm

theorem Matching.twenty_two (h : Matching S) : 22 ≤ S.card := by
  have hc := h.perfect.count
  have hn := h.large
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (ordinaryLines S).card by omega)
  have := h.unrelated_count hl
  have := h.two_unrelated hl
  omega

end Orchard.KM

namespace Orchard.Small

variable {S : Finset Point}

theorem strict_below_22 (he : S.card % 2 = 0) (hn : 6 < S.card) (hn' : S.card < 22) :
    S.card < 2 * defects S := by
  have hc := even_degree_bound he
  by_contra! h
  have hm : KM.Matching S :=
    ⟨perfect_of_count he (by omega),even_no_high he (by omega),hn⟩
  exact hn'.not_ge hm.twenty_two

theorem upper_18_47 (hn : S.card = 18) : triples S ≤ 47 := by
  have h := strict_below_22 (S := S) (by omega) (by omega) (by omega)
  have he := pair_equation S
  rw [hn] at he h
  omega

theorem upper_20_59 (hn : S.card = 20) : triples S ≤ 59 := by
  have h := strict_below_22 (S := S) (by omega) (by omega) (by omega)
  have he := pair_equation S
  rw [hn] at he h
  omega

end Orchard.Small

#print axioms Orchard.KM.Matching.no_arc
#print axioms Orchard.KM.Matching.corner_unique
#print axioms Orchard.KM.Matching.twenty_two
#print axioms Orchard.Small.upper_18_47
#print axioms Orchard.Small.upper_20_59
