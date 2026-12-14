import Orchard.WiringMoves

/-!
# Two adjacent-reversal runs forced by an ordinary edge

Both runs use the same finite cells. Costs count actual pair and triple
moves. The two excess costs sum to three, while the total triple count
is fixed by deleting the two points at infinity.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

structure Run {α : Type} [DecidableEq α] (T : Finset α) (X Y : α → ℝ)
    (e t : ℕ) : Prop where
  parity : (needs T X Y).card % 2 = 0
  total : (∑ a ∈ T, (inversions T X Y a).card) / 2 =
    (needs T X Y).card / 2 + e + 3*t
  moves : Sortable T (Before Y X) (Before X Y) ((needs T X Y).card / 2 + e) t

def TwoRuns {α : Type} [DecidableEq α] (T : Finset α) (X Y : α → ℝ) (r : ℕ) : Prop :=
  ∃ e₁ e₂ t₁ t₂ : ℕ, e₁ + e₂ = 3 ∧ (e₁ ≤ 1 ∨ e₂ ≤ 1) ∧ t₁ + t₂ = r ∧
    (needs T X Y).card + (needs T (-X) Y).card = T.card ∧
    Run T X Y e₁ t₁ ∧ Run T (-X) Y e₂ t₂

variable {S T : Finset Point} {X Y : Point → ℝ} {p q c : Point} {m r : ℕ}

theorem ExactChart.run (h : ExactChart S T X Y) :
    Run T X Y (extra S T X Y) (crossings S T X Y 3).card := by
  obtain ⟨hp,ht⟩ := h.sector_count
  refine ⟨hp,ht,?_⟩
  have hc := h.ordinary_split
  have hs := h.sortable
  rwa [show (crossings S T X Y 2).card = (needs T X Y).card / 2 + extra S T X Y by omega] at hs

namespace LeafGrid
variable (g : LeafGrid S p q c m)
include g

theorem triple_count :
    (crossings S (off S p q) (coord p q c) (coord q p c) 3).card +
    (crossings S (off S p q) (-(coord p q c)) (coord q p c) 3).card + 2*m = triples S := by
  rw [← card_union_of_disjoint (sides_disjoint g.chart), g.sides (by decide : 2 ≤ 3)]
  have hi : ((tripleLines S).filter fun l => p ∈ l ∨ q ∈ l) =
      incidentLines S p 3 ∪ incidentLines S q 3 := by
    ext l
    simp only [incidentLines, tripleLines, mem_union, mem_filter]
    grind
  have hd : Disjoint (incidentLines S p 3) (incidentLines S q 3) := by
    apply disjoint_left.mpr
    intro l hl hq
    obtain ⟨⟨h₀,h₁⟩,h₂⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
    have h₃ := ((mem_incidentLines (by decide : 2 ≤ 3)).mp hq).2
    rw [line_unique h₀ h₂ h₃ g.ne,(mem_ordinaryLines.mp g.edge).2] at h₁
    contradiction
  have hc := card_filter_add_card_filter_not (s := tripleLines S) (fun l => p ∈ l ∨ q ∈ l)
  rw [hi,card_union_of_disjoint hd] at hc
  simp only [not_or] at hc
  have hs := off_card S p q
  rw [(mem_ordinaryLines.mp g.edge).2,g.size] at hs
  have hp := incident_partition g.first
  have hq := incident_partition g.second
  rw [(mem_filter.mp g.left).2] at hp
  rw [(mem_filter.mp g.right).2] at hq
  unfold triples tripleLines at *
  omega

theorem two_runs (he : 2 * defects S = S.card + 6) (ht : triples S = r + 2*m) :
    TwoRuns (off S p q) (coord p q c) (coord q p c) r := by
  have h := g.three_extra he
  have hs := g.triple_count
  exact ⟨_,_,_,_,h.total,h.cheap,by omega,h.sum.trans g.size.symm,
    g.exactChart.run,g.exactChart.opposite.run⟩

end LeafGrid
end Orchard.Wiring

namespace Orchard.Small
open KM Wiring

variable {S : Finset Point}

theorem two_runs_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    ∃ p q c, LeafGrid S p q c 8 ∧ TwoRuns (off S p q) (coord p q c) (coord q p c) 31 := by
  obtain ⟨p,q,c,g,_⟩ := two_sectors_18 hn ht
  have hu := upper_18_47 hn
  exact ⟨p,q,c,g,g.two_runs (surplus_18 hn ht).size (by omega)⟩

theorem two_runs_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    ∃ p q c, LeafGrid S p q c 9 ∧ TwoRuns (off S p q) (coord p q c) (coord q p c) 41 := by
  obtain ⟨p,q,c,g,_⟩ := two_sectors_20 hn ht
  have hu := upper_20_59 hn
  exact ⟨p,q,c,g,g.two_runs (surplus_20 hn ht).size (by omega)⟩

end Orchard.Small

#print axioms Orchard.Wiring.LeafGrid.triple_count
#print axioms Orchard.Wiring.LeafGrid.two_runs
#print axioms Orchard.Small.two_runs_18
#print axioms Orchard.Small.two_runs_20
