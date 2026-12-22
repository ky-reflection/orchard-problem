import Orchard.WiringMarked
import Orchard.WiringDirection
import Orchard.WiringBudget

/-!
# Simultaneous directional constraints for the ordinary graph

Marking an edge reverses both directional contributions at both
endpoints. For each finite wire the signed horizontal sum equals
the horizontal partner direction, and the signed vertical sum equals
the vertical partner direction. Only two marks are available in
the three-extra case.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S T : Finset Point} {X Y : Point → ℝ} {m : ℕ}
  {p q c : Point} {L M H N : Finset (Set Point)}

theorem net_union (hl : Disjoint L H) (hm : Disjoint M N)
    (S : Finset Point) (X : Point → ℝ) (a : Point) :
    net S X (L ∪ H) (M ∪ N) a = net S X L M a + net S X H N a := by
  unfold net totalFlow
  rw [sum_union hl,sum_union hm]
  ring

theorem totalFlow_neg (S : Finset Point) (X : Point → ℝ) (L : Finset (Set Point)) (a : Point) :
    totalFlow S (-X) L a = -totalFlow S X L a := by
  have he (B : Finset Point) : localFlow (-X) B a = -localFlow X B a := by
    unfold localFlow
    split <;> simp only [direction_neg,sum_neg_distrib,neg_zero]
  simp only [totalFlow,he,sum_neg_distrib]

theorem net_neg (S : Finset Point) (X : Point → ℝ) (L M : Finset (Set Point)) (a : Point) :
    net S (-X) L M a = -net S X L M a := by
  rw [net,totalFlow_neg,totalFlow_neg,net]
  ring

structure Directed (S T : Finset Point) (X Y : Point → ℝ) (L M : Finset (Set Point)) : Prop where
  subset : M ⊆ L
  horizontal : ∀ a ∈ T, net S X L M a = partnerSign T Y X a
  vertical : ∀ a ∈ T, net S Y L M a = partnerSign T X Y a

theorem ExactChart.signed (h : ExactChart S T X Y) (ht : T.card = 2*m)
    (hm : 0 < m) (hi : Separates T X Y) (hx : Twice T X) (hy : Twice T Y) :
    ∃ M, Directed S T X Y (crossings S T X Y 2 ∪ crossings S T (-X) Y 2) M ∧
      2*m + 3*M.card ≤ 2*((crossings S T X Y 2).card + (crossings S T (-X) Y 2).card) := by
  have hn : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hi.indexed hn
  obtain ⟨w,hw⟩ := hi.neg.indexed hn
  obtain ⟨M,hM⟩ := h.marked hv
  obtain ⟨N,hN⟩ := h.opposite.marked hw
  have hd : Disjoint (crossings S T X Y 2) (crossings S T (-X) Y 2) := sides_disjoint h.toChart
  have hd' := hd.mono hM.subset hN.subset
  refine ⟨M ∪ N,⟨union_subset_union hM.subset hN.subset,?_,?_⟩,?_⟩
  · intro a ha
    have he := hN.first _ ha
    rw [net_neg,hx.parity_neg ha,hy.parity_other_neg hi.swap ha] at he
    rw [net_union hd hd',hM.first _ ha,hy.sign hi.swap ha]
    omega
  · intro a ha
    rw [net_union hd hd',hM.second _ ha,hN.second _ ha,hx.parity_neg ha,
      hy.parity_other_neg hi.swap ha,hx.sign hi ha]
    omega
  have hb := hM.schedule.budget ht hy
  have hc := hN.schedule.budget ht hy
  rw [hv.start ht hx] at hb
  rw [hw.start ht hx.neg] at hc
  rw [card_union_of_disjoint hd']
  omega

theorem LeafGrid.directed (g : LeafGrid S p q c m) (hm : 0 < m) :
    ∃ M, Directed S (off S p q) (coord p q c) (coord q p c)
      ((ordinaryLines S).erase (line p q)) M ∧
      2*m + 3*M.card + 2 ≤ 2*(ordinaryLines S).card := by
  have hi : Separates (off S p q) (coord p q c) (coord q p c) :=
    fun _ ha _ hb he hf => g.distinct ha hb (Prod.ext he hf)
  obtain ⟨M,hM,hb⟩ := g.exactChart.signed g.size hm hi g.rows g.columns
  rw [g.ordinary_union] at hM
  have := g.ordinary_count
  exact ⟨M,hM,by omega⟩

theorem LeafGrid.two_marks (g : LeafGrid S p q c m) (hm : 0 < m)
    (he : 2 * defects S = S.card + 6) :
    ∃ M, Directed S (off S p q) (coord p q c) (coord q p c)
      ((ordinaryLines S).erase (line p q)) M ∧ M.card ≤ 2 := by
  obtain ⟨M,hM,hb⟩ := g.directed hm
  have hc := off_card S p q
  rw [g.size,(mem_ordinaryLines.mp g.edge).2] at hc
  rw [defects_eq_ordinary g.small] at he
  exact ⟨M,hM,by omega⟩

end Orchard.Wiring

#print axioms Orchard.Wiring.ExactChart.signed
#print axioms Orchard.Wiring.LeafGrid.directed
#print axioms Orchard.Wiring.LeafGrid.two_marks
