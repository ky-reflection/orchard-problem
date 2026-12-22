import Orchard.KMSigns

/-!
# The pointwise inequality in the Kelly–Moser count

If there is no ordinary incidence, every exposed line is ordinary.
With one ordinary incidence, the second endpoint q is the only possible
exception to radial repetition. Either the dual values at q are all on
one side of 1, or maximizing and minimizing at q give two exposed lines
that avoid q. Both cases supply at least two ordinary neighbours.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def neighbours (S : Finset Point) (p : Point) : Finset (Set Point) :=
  (ordinaryLines S).filter fun l => ∃ d ∈ vertices (dual S p), plane p d = l

variable {S : Finset Point} {p q d : Point}

theorem normal_witness {a b : Point} (ha : a ∈ S) (hb : b ∈ S) (h : p ∉ line a b) :
    ∃ d ∈ dual S p, a ∈ pointsOn S (plane p d) ∧ b ∈ pointsOn S (plane p d) := by
  refine ⟨normal p a b, mem_dual_normal ha hb h, ?_⟩
  rw [plane_normal h]
  exact ⟨mem_pointsOn.mpr ⟨ha, left_mem_line _ _⟩, mem_pointsOn.mpr ⟨hb, right_mem_line _ _⟩⟩

private theorem all_neighbours (h : ∀ d ∈ vertices (dual S p), plane p d ∈ ordinaryLines S) :
    (vertices (dual S p)).card ≤ (neighbours S p).card := by
  apply card_le_card_of_injOn (plane p)
  · exact fun d hd => mem_filter.mpr ⟨h d hd, d, hd, rfl⟩
  · exact (plane_inj p S).mono fun _ hd => (mem_vertices.mp hd).1

theorem ordinary_if {d : Point} (hd : d ∈ vertices (dual S p))
    (h : ∀ a ∈ pointsOn S (plane p d), Repeated S p a) : plane p d ∈ ordinaryLines S := by
  obtain ⟨hd, v, hv⟩ := mem_vertices.mp hd
  obtain ⟨hl, hc⟩ := mem_lines.mp (mem_dual.mp hd)
  apply mem_ordinaryLines.mpr
  refine ⟨hl, le_antisymm (le_of_not_gt ?_) hc⟩
  intro h₃
  obtain ⟨a, ha, b, hb, c, hcc, hab, hac, hbc⟩ := two_lt_card.mp h₃
  exact no_three hv ha hb hcc hab hac hbc (h a ha) (h b hb) (Or.inl (h c hcc))

theorem zero_rank (hp : p ∈ S) (he : (incidentLines S p 2).card = 0)
    (ho : 0 < (ordinaryLines S).card) : 3 ≤ (neighbours S p).card := by
  have h₀ (a : Point) (ha : a ∈ S) (hne : p ≠ a) : Repeated S p a := by
    rcases ordinary_or_repeated hp ha hne with h | h
    · rw [card_eq_zero.mp he] at h
      exact (notMem_empty _ h).elim
    · exact h
  have hr (d : Point) (a : Point) (ha : a ∈ pointsOn S (plane p d)) : Repeated S p a :=
    h₀ a (mem_pointsOn.mp ha).1 (ne_center (mem_pointsOn.mp ha).2)
  apply le_trans _ (all_neighbours fun d hd => ordinary_if hd (hr d))
  obtain ⟨l, hl⟩ := card_pos.mp ho
  have hout : p ∉ l := by
    intro hpl
    have hm : l ∈ incidentLines S p 2 := mem_filter.mpr ⟨hl, hpl⟩
    rw [card_eq_zero.mp he] at hm
    exact notMem_empty _ hm
  obtain ⟨hi, hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨a, ha, b, hb, hn⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨has, ha⟩ := mem_pointsOn.mp ha
  obtain ⟨hbs, hb⟩ := mem_pointsOn.mp hb
  rw [line_unique hi ha hb hn] at hout
  obtain ⟨d, hd, ha', hb'⟩ := normal_witness has hbs hout
  exact three_of_repeated hd ha' hb' hn (hr d _ ha') (hr d _ hb')

/-- All directions at p, except for the ordinary direction pq, repeat. -/
theorem single_direction (hp : p ∈ S) (he : (incidentLines S p 2).card = 1) :
    ∃ q ∈ S, p ≠ q ∧ line p q ∈ ordinaryLines S ∧
      ∀ r ∈ S, p ≠ r → r ≠ q → Repeated S p r := by
  obtain ⟨l, hl⟩ := card_eq_one.mp he
  have hm : l ∈ incidentLines S p 2 := by rw [hl]; exact mem_singleton_self _
  obtain ⟨⟨hi, hc⟩, hp'⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hm
  have hps : p ∈ pointsOn S l := mem_pointsOn.mpr ⟨hp, hp'⟩
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase p).card by
    rw [card_erase_of_mem hps, hc]; decide)
  obtain ⟨hqp, hq⟩ := mem_erase.mp hq
  obtain ⟨hqs, hq'⟩ := mem_pointsOn.mp hq
  refine ⟨q, hqs, hqp.symm, ?_, ?_⟩
  · rw [← line_unique hi hp' hq' hqp.symm]
    exact (mem_filter.mp hm).1
  intro r hr hpr hrq
  rcases ordinary_or_repeated hp hr hpr with h | h
  · rw [hl, mem_singleton] at h
    exact ⟨q, hqs, hqp, hrq.symm, h.symm ▸ hq'⟩
  · exact h

private theorem side_ordinary (hd : d ∈ vertices (dual S p)) (hq : OneSide S p q)
    (hr : ∀ a ∈ S, p ≠ a → a ≠ q → Repeated S p a) :
    plane p d ∈ ordinaryLines S := by
  obtain ⟨hd, v, hv⟩ := mem_vertices.mp hd
  obtain ⟨hl, hc⟩ := mem_lines.mp (mem_dual.mp hd)
  have hr' (a : Point) (ha : a ∈ pointsOn S (plane p d)) (hne : a ≠ q) :=
    hr a (mem_pointsOn.mp ha).1 (ne_center (mem_pointsOn.mp ha).2) hne
  apply mem_ordinaryLines.mpr
  refine ⟨hl, le_antisymm (le_of_not_gt ?_) hc⟩
  intro h₃
  obtain ⟨a, ha, b, hb, c, hcc, hab, hac, hbc⟩ := two_lt_card.mp h₃
  by_cases ea : a = q
  · subst a
    exact no_three hv hb hcc ha hbc hab.symm hac.symm
      (hr' b hb hab.symm) (hr' c hcc hac.symm) (.inr hq)
  by_cases eb : b = q
  · subst b
    exact no_three hv ha hcc hb hac hab hbc.symm
      (hr' a ha hab) (hr' c hcc hbc.symm) (.inr hq)
  refine no_three hv ha hb hcc hab hac hbc (hr' a ha ea) (hr' b hb eb) ?_
  by_cases ec : c = q
  · exact .inr (ec.symm ▸ hq)
  · exact .inl (hr' c hcc ec)

theorem one_rank (hp : p ∈ S) (he : (incidentLines S p 2).card = 1)
    (hn : 3 ≤ S.card) : 2 ≤ (neighbours S p).card := by
  obtain ⟨q, hq, hpq, ho, hr⟩ := single_direction hp he
  have hc := (mem_ordinaryLines.mp ho).2
  obtain ⟨a, ha, ha'⟩ := not_subset.mp
    (show ¬ S ⊆ pointsOn S (line p q) from fun h => by have := card_le_card h; omega)
  have ha'' : a ∉ line p q := fun h => ha' (mem_pointsOn.mpr ⟨ha,h⟩)
  have hpa : p ≠ a := fun h => ha'' (h ▸ left_mem_line p q)
  have haq : a ≠ q := fun h => ha'' (h.symm ▸ right_mem_line p q)
  have hout : p ∉ line a q := by
    rw [← area_ne_iff, area_swap, neg_ne_zero, ne_eq, area_eq_zero]
    exact ha''
  obtain ⟨d, hd, had, hqd⟩ := normal_witness ha hq hout
  by_cases hq₀ : OneSide S p q
  · have hn' := all_neighbours fun _ hd => side_ordinary hd hq₀ hr
    obtain ⟨e, he, hed, _⟩ := another (mem_pointsOn.mp had).2 (mem_pointsOn.mp hqd).2
      haq hq (hr a ha hpa haq)
    exact (two_vertices he hd hed).trans hn'
  · unfold OneSide at hq₀
    push Not at hq₀
    obtain ⟨⟨e, he, heq⟩, f, hf, hfq⟩ := hq₀
    obtain ⟨i, hi, hi'⟩ := exposed_min ⟨d, hd⟩ (vec p q)
    obtain ⟨j, hj, hj'⟩ := exposed_max ⟨d, hd⟩ (vec p q)
    have hiq := lt_of_le_of_lt (hi' f hf) hfq
    have hjq := lt_of_lt_of_le heq (hj' e he)
    have hmem (z : Point) (hz : z ∈ vertices (dual S p)) (hzq : dot z (vec p q) ≠ 1) :
        plane p z ∈ neighbours S p := by
      refine mem_filter.mpr ⟨ordinary_if hz ?_, z, hz, rfl⟩
      intro x hx
      obtain ⟨hxs, hx⟩ := mem_pointsOn.mp hx
      exact hr x hxs (ne_center hx) (fun heq => hzq (mem_plane.mp (heq ▸ hx)))
    apply one_lt_card.mpr
    refine ⟨_, hmem i hi hiq.ne, _, hmem j hj hjq.ne', ?_⟩
    intro hij
    have heq' := plane_inj p S (mem_vertices.mp hi).1 (mem_vertices.mp hj).1 hij
    exact (hiq.trans hjq).ne (heq' ▸ rfl)

/-- Weights are doubled so the argument uses only natural numbers. -/
theorem row_bound (hp : p ∈ S) (hn : 3 ≤ S.card) (ho : 0 < (ordinaryLines S).card) :
    6 ≤ 3 * (incidentLines S p 2).card + 2 * (neighbours S p).card := by
  by_cases h₀ : (incidentLines S p 2).card = 0
  · have := zero_rank hp h₀ ho
    omega
  by_cases h₁ : (incidentLines S p 2).card = 1
  · have := one_rank hp h₁ hn
    omega
  omega

end Orchard.KM

#print axioms Orchard.KM.zero_rank
#print axioms Orchard.KM.one_rank
#print axioms Orchard.KM.row_bound
