import Orchard.KMMutual

/-!
# The directed graph of exposures

Each ordinary line points to the exposed ordinary lines at either
endpoint. For a perfect matching with no high lines on more than six
points there are four distinct incoming and four distinct outgoing
arcs at each vertex. This already excludes such matchings below 18.
At 18 every pair is oriented. At 20 exactly one other ordinary line
is unrelated to a given one.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def Arc (S : Finset Point) (l k : Set Point) : Prop :=
  ∃ p ∈ pointsOn S l, k ∈ neighbours S p

def outgoing (S : Finset Point) (l : Set Point) :=
  (ordinaryLines S).filter (Arc S l)

def incoming (S : Finset Point) (l : Set Point) :=
  (ordinaryLines S).filter fun k => Arc S k l

def unrelated (S : Finset Point) (l : Set Point) :=
  ((ordinaryLines S).erase l) \ (outgoing S l ∪ incoming S l)

variable {S : Finset Point} {l k : Set Point} {p q : Point}

theorem arc_irrefl (S : Finset Point) (l : Set Point) : ¬ Arc S l l := by
  rintro ⟨_, hp, he⟩
  exact neighbour_avoids he (mem_pointsOn.mp hp).2

theorem matched_end (hl : l ∈ ordinaryLines S) (hp : p ∈ pointsOn S l) :
    ∃ q ∈ S, p ≠ q ∧ l = line p q := by
  obtain ⟨hi,hc⟩ := mem_ordinaryLines.mp hl
  have hs := card_erase_add_one hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by omega)
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact ⟨q,(mem_pointsOn.mp hq).1,hne.symm,
    line_unique hi (mem_pointsOn.mp hp).2 (mem_pointsOn.mp hq).2 hne.symm⟩

theorem Matching.arc_asymm (h : Matching S) (hl : l ∈ ordinaryLines S) (hk : k ∈ ordinaryLines S)
    (h₁ : Arc S l k) (h₂ : Arc S k l) : False := by
  obtain ⟨p,hp,he⟩ := h₁
  obtain ⟨a,ha,hf⟩ := h₂
  obtain ⟨q,hq,hpq,rfl⟩ := matched_end hl hp
  obtain ⟨b,hb,hab,rfl⟩ := matched_end hk ha
  exact h.no_mutual (mem_pointsOn.mp hp).1 hq hpq hl (mem_pointsOn.mp ha).1 hb hab hk he hf

theorem Matching.outgoing_count (h : Matching S) (hl : l ∈ ordinaryLines S) :
    (outgoing S l).card = 4 := by
  obtain ⟨hi,hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  have hp' := (mem_pointsOn.mp hp).1
  have hq' := (mem_pointsOn.mp hq).1
  have he : pointsOn S l = {p,q} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hp (singleton_subset_iff.mpr hq)
    simp [hc,hpq]
  have he' : outgoing S l = neighbours S p ∪ neighbours S q := by
    ext k
    rw [outgoing,mem_filter,Arc,he,mem_union]
    constructor
    · rintro ⟨_,r,hr,hk⟩
      rw [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact .inl hk
      exact .inr hk
    rintro (hk | hk)
    · exact ⟨(mem_filter.mp hk).1,p,by simp,hk⟩
    exact ⟨(mem_filter.mp hk).1,q,by simp,hk⟩
  have hd : Disjoint (neighbours S p) (neighbours S q) := by
    rw [line_unique hi (mem_pointsOn.mp hp).2 (mem_pointsOn.mp hq).2 hpq] at hl
    exact disjoint_left.mpr fun _ h₁ h₂ => h.no_common hp' hq' hpq hl h₁ h₂
  rw [he',card_union_of_disjoint hd,h.perfect.row_eq h.three hp',h.perfect.row_eq h.three hq']

theorem Matching.incoming_count (h : Matching S) (hl : l ∈ ordinaryLines S) :
    (incoming S l).card = 4 := by
  have hem (p : Point) (hp : p ∈ exposedAt S l) :
      ∃ k ∈ ordinaryLines S, p ∈ k := by
    have hs := (mem_filter.mp hp).1
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (incidentLines S p 2).card by
      rw [h.perfect p hs]; decide)
    exact ⟨k,mem_filter.mp hk⟩
  choose g hg hpg using hem
  rw [← h.perfect.column_eq h.three hl]
  symm
  apply card_bij g
  · intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hg p hp,p,mem_pointsOn.mpr ⟨hs,hpg p hp⟩,he⟩
  · intro p hp q hq he
    by_contra hpq
    have heq := line_unique (mem_ordinaryLines.mp (hg q hq)).1 (he ▸ hpg p hp) (hpg q hq) hpq
    have ho : line p q ∈ ordinaryLines S := heq ▸ hg q hq
    exact h.no_common (mem_filter.mp hp).1 (mem_filter.mp hq).1 hpq ho
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  · intro k hk
    obtain ⟨hk,p,hp,he⟩ := mem_filter.mp hk
    obtain ⟨hp,hpk⟩ := mem_pointsOn.mp hp
    exact ⟨p,mem_filter.mpr ⟨hp,he⟩,h.perfect.unique hp (hg _ _) hk (hpg _ _) hpk⟩

theorem Matching.unrelated_count (h : Matching S) (hl : l ∈ ordinaryLines S) :
    (unrelated S l).card + 9 = (ordinaryLines S).card := by
  have hd : Disjoint (outgoing S l) (incoming S l) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      h.arc_asymm hl (mem_filter.mp h₁).1 (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  have hs : outgoing S l ∪ incoming S l ⊆ (ordinaryLines S).erase l := by
    intro k hk
    rcases mem_union.mp hk with he | he
    · obtain ⟨he,ha⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨fun h => arc_irrefl S l (h ▸ ha),he⟩
    obtain ⟨he,ha⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨fun h => arc_irrefl S l (h ▸ ha),he⟩
  have hc := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint hd,h.outgoing_count hl,h.incoming_count hl] at hc
  have := card_erase_add_one hl
  unfold unrelated
  omega

theorem Matching.eighteen (h : Matching S) : 18 ≤ S.card := by
  have hc := h.perfect.count
  have hn := h.large
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (ordinaryLines S).card by omega)
  have := h.unrelated_count hl
  omega

theorem mem_unrelated : k ∈ unrelated S l ↔
    k ∈ ordinaryLines S ∧ k ≠ l ∧ ¬ Arc S l k ∧ ¬ Arc S k l := by
  simp only [unrelated,mem_sdiff,mem_erase,mem_union,outgoing,incoming,mem_filter]
  tauto

end Orchard.KM

namespace Orchard.Small
open KM
variable {S : Finset Point} {l k : Set Point}

theorem matching_18 (hn : S.card = 18) (ht : triples S = 48) : Matching S :=
  ⟨perfect_18 hn ht, (paired_18 hn (by omega)).1.small, by omega⟩

theorem matching_20 (hn : S.card = 20) (ht : triples S = 60) : Matching S :=
  ⟨perfect_20 hn ht, (paired_20 hn (by omega)).1.small, by omega⟩

theorem tournament_18 (hn : S.card = 18) (ht : triples S = 48)
    (hl : l ∈ ordinaryLines S) (hk : k ∈ ordinaryLines S) (hne : k ≠ l) :
    Arc S l k ∨ Arc S k l := by
  have h := matching_18 hn ht
  have hc := h.perfect.count
  have hu := h.unrelated_count hl
  by_contra! he
  have hm : k ∈ unrelated S l := mem_unrelated.mpr ⟨hk,hne,he⟩
  have := card_pos.mpr ⟨k,hm⟩
  omega

theorem missing_pair_20 (hn : S.card = 20) (ht : triples S = 60)
    (hl : l ∈ ordinaryLines S) :
    ∃! k, k ∈ ordinaryLines S ∧ k ≠ l ∧ ¬ Arc S l k ∧ ¬ Arc S k l := by
  have h := matching_20 hn ht
  have hc := h.perfect.count
  have hu := h.unrelated_count hl
  obtain ⟨k,hk⟩ := card_eq_one.mp (show (unrelated S l).card = 1 by omega)
  simp_rw [← mem_unrelated,hk,mem_singleton]
  exact existsUnique_eq

theorem even_strict (he : S.card % 2 = 0) (hn : 6 < S.card) (hn' : S.card < 18) :
    S.card < 2 * defects S := by
  have hc := even_degree_bound he
  by_contra! h
  have hm : Matching S :=
    ⟨perfect_of_count he (by omega), even_no_high he (by omega), hn⟩
  exact hn'.not_ge hm.eighteen

theorem upper_8 (hn : S.card = 8) : triples S ≤ formula 8 := by
  have h := even_strict (S := S) (by omega) (by omega) (by omega)
  have he := pair_equation S
  rw [hn] at he h
  change triples S ≤ 7
  omega

theorem upper_12 (hn : S.card = 12) : triples S ≤ formula 12 := by
  have h := even_strict (S := S) (by omega) (by omega) (by omega)
  have he := pair_equation S
  rw [hn] at he h
  change triples S ≤ 19
  omega

theorem upper_14_27 (hn : S.card = 14) : triples S ≤ 27 := by
  have h := even_strict (S := S) (by omega) (by omega) (by omega)
  have he := pair_equation S
  rw [hn] at he h
  omega

end Orchard.Small

#print axioms Orchard.KM.Matching.eighteen
#print axioms Orchard.Small.tournament_18
#print axioms Orchard.Small.missing_pair_20
#print axioms Orchard.Small.upper_8
#print axioms Orchard.Small.upper_12
#print axioms Orchard.Small.upper_14_27
