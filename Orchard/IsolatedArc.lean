import Orchard.WiringAxes

/-!
# Isolated points either form an arc or force three expensive sectors

For 2m+3 originals the incident triples of an isolated point number
m+1. If there are more than m+2 isolated originals, two other
isolated points must share one of those lines. The three-sector
bound then improves the ordinary-line count.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small

def ArcSet (I : Finset Point) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, p ≠ q → ∀ r ∈ I, r ∈ line p q → r = p ∨ r = q

variable {S I : Finset Point} {p q r : Point} {m : ℕ}

theorem isolated_arc (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (ho : (ordinaryLines S).card < 3*((m+1)/2)) :
    ArcSet (isolated S) := by
  intro p hp q hq hpq r hr hl
  by_contra! he
  exact ho.not_ge (Wiring.isolated_third hn hm hh hp hq hr hpq he.1 he.2 hl)

theorem ArcSet.pencil_injective (h : ArcSet I) (hp : p ∈ I) :
    Set.InjOn (line p) ↑(I.erase p) := by
  intro q hq r hr he
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have hm : r ∈ line p q := he.symm ▸ right_mem_line p r
  exact ((h _ hp _ hq hqp.symm _ hr hm).resolve_left hrp).symm

theorem isolated_arc_bound (hn : S.card = 2*m+3) (h : ArcSet (isolated S)) :
    (isolated S).card ≤ m+2 := by
  by_cases hu : (isolated S).Nonempty
  · obtain ⟨p,hp⟩ := hu
    have hs : ((isolated S).erase p).image (line p) ⊆ incidentLines S p 3 := by
      intro l hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
      obtain ⟨hqp,hq⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨isolated_line hp (mem_filter.mp hq).1 hqp.symm,left_mem_line _ _⟩
    have hc := card_le_card hs
    rw [card_image_iff.mpr (h.pencil_injective hp),card_erase_of_mem hp] at hc
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    have := incident_partition hp
    omega
  simp [not_nonempty_iff_eq_empty.mp hu]

theorem ordinary_half_odd (hn : S.card = 2*m+3) (hm : 3 ≤ m) (hh : highLines S = ∅) :
    m+1 ≤ (ordinaryLines S).card := by
  by_contra! ho
  have hs := isolated_arc_bound hn (isolated_arc hn (by omega) hh (by omega))
  have hi := odd_heavy_count (S := S) (by omega)
  rw [defects_eq_ordinary hh] at hi
  omega

theorem upper_21_66 (hn : S.card = 21) : triples S ≤ 66 := by
  by_contra! ht
  have hk := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have hc := pair_equation S
  rw [hn] at hc
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have ho := ordinary_half_odd (m := 9) hn (by decide) hh
  rw [defects_eq_ordinary hh] at hc
  omega

theorem upper_23_80 (hn : S.card = 23) : triples S ≤ 80 := by
  by_contra! ht
  have hk := kelly_moser_of_triple (S := S) (by omega) (by omega)
  have hc := pair_equation S
  rw [hn] at hc
  have hh : highLines S = ∅ := no_high_of_small_surplus (by omega)
  have ho := ordinary_half_odd (m := 10) hn (by decide) hh
  rw [defects_eq_ordinary hh] at hc
  omega

theorem arc_17_42 (hn : S.card = 17) (ht : 42 ≤ triples S) :
    ArcSet (isolated S) ∧ 7 ≤ (isolated S).card ∧ (isolated S).card ≤ 9 := by
  obtain ⟨hh,h⟩ := candidates_17 hn (by omega)
  have ha := isolated_arc (m := 7) hn (by decide) hh (by omega)
  exact ⟨ha,by omega,isolated_arc_bound (m := 7) hn ha⟩

theorem arc_19_54 (hn : S.card = 19) (ht : 54 ≤ triples S) :
    ArcSet (isolated S) ∧ (isolated S).card = 10 := by
  obtain ⟨hh,h⟩ := candidates_19 hn (by omega)
  have ha := isolated_arc (m := 8) hn (by decide) hh (by omega)
  have := isolated_arc_bound (m := 8) hn ha
  exact ⟨ha,by omega⟩

end Orchard.Small

#print axioms Orchard.Small.ordinary_half_odd
#print axioms Orchard.Small.upper_21_66
#print axioms Orchard.Small.upper_23_80
#print axioms Orchard.Small.arc_17_42
#print axioms Orchard.Small.arc_19_54
