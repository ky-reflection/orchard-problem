import Orchard.WiringNet

/-!
# Ordinary neighbours on one side of a projected point

A point whose ordinary neighbours lie on just one side along an axis
uses at least (degree − 1)/2 marks there. This includes each point in
an extreme projected fibre. In particular a vertex of degree seven
must have ordinary neighbours on both sides along both axes when
the total ordinary surplus is three.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S T : Finset Point} {p q c a b : Point} {m : ℕ}
  {L M : Finset (Set Point)} {X Y : Point → ℝ}

def OneWay (S : Finset Point) (X : Point → ℝ) (L : Finset (Set Point)) (a : Point) : Prop :=
  ∀ b ∈ S, a ≠ b → line a b ∈ L → X a < X b

def Fan (S : Finset Point) (X : Point → ℝ) (L : Finset (Set Point)) (a : Point) : Prop :=
  OneWay S X L a ∨ OneWay S (-X) L a

theorem OneWay.mono (h : OneWay S X L a) (hs : M ⊆ L) : OneWay S X M a :=
  fun _ hb hne hl => h _ hb hne (hs hl)

theorem OneWay.total (h : OneWay S X L a) (ha : a ∈ S) (hl : L ⊆ ordinaryLines S) :
    totalFlow S X L a = ((L.filter (a ∈ ·)).card : ℤ) := by
  have hf (l : Set Point) (he : l ∈ L) :
      localFlow X (pointsOn S l) a = if a ∈ l then 1 else 0 := by
    by_cases hp : a ∈ l
    · have hp' := mem_pointsOn.mpr (show a ∈ S ∧ a ∈ l from ⟨ha,hp⟩)
      obtain ⟨b,hb,hne,e⟩ := matched_end (hl he) hp'
      have hb' : b ∈ pointsOn S l := mem_pointsOn.mpr ⟨hb,e.symm ▸ right_mem_line a b⟩
      have heq : pointsOn S l = {a,b} := by
        symm
        refine eq_of_subset_of_card_le (insert_subset hp' (singleton_subset_iff.mpr hb')) ?_
        rw [(mem_ordinaryLines.mp (hl he)).2]
        simp [hne]
      have hlt := h b hb hne (e ▸ he)
      rw [heq,ite_eq_left hp]
      exact (flow_two hlt).1
    simp [localFlow,hp]
  rw [totalFlow,sum_congr rfl hf,← sum_filter]
  simp

theorem partner_le_one (hy : Twice T Y) (hi : Separates T X Y) (ha : a ∈ T) :
    partnerSign T Y X a ≤ 1 := by
  rw [hy.sign hi.swap ha,parity]
  omega

theorem Fan.cap (h : Fan S X L a) (ha : a ∈ S) (ht : a ∈ T)
    (hl : L ⊆ ordinaryLines S) (hm : M ⊆ L)
    (hy : Twice T Y) (hi : Separates T X Y)
    (he : net S X L M a = partnerSign T Y X a) :
    (L.filter (a ∈ ·)).card ≤ 1 + 2*(M.filter (a ∈ ·)).card := by
  rcases h with h|h
  · have := partner_le_one hy hi ht
    rw [net,h.total ha hl,(h.mono hm).total ha (Subset.trans hm hl)] at he
    omega
  have hn : net S (-X) L M a = partnerSign T Y (-X) a := by
    rw [net_neg,he]
    simp only [partnerSign,direction_neg,sum_neg_distrib]
  have := partner_le_one hy hi.neg ht
  rw [net,h.total ha hl,(h.mono hm).total ha (Subset.trans hm hl)] at hn
  omega

namespace LeafGrid
variable (g : LeafGrid S p q c m)
include g

theorem projection (ha : a ∈ off S p q) (hb : b ∈ S)
    (hl : line a b ∈ (ordinaryLines S).erase (line p q)) :
    b ∈ off S p q ∧ coord p q c a ≠ coord p q c b ∧ coord q p c a ≠ coord q p c b := by
  obtain ⟨hne,hl⟩ := mem_erase.mp hl
  have he := g.outside_edge hl hne
  have ht := g.finite_of_avoids he.1 he.2
    (mem_pointsOn.mpr ⟨hb,right_mem_line _ _⟩)
  exact ⟨ht,(g.avoids_iff ha ht).mp he⟩

theorem fan_cap (ha : a ∈ off S p q)
    (hh : Directed S (off S p q) (coord p q c) (coord q p c)
      ((ordinaryLines S).erase (line p q)) M)
    (he : Fan S (coord p q c) ((ordinaryLines S).erase (line p q)) a ∨
      Fan S (coord q p c) ((ordinaryLines S).erase (line p q)) a) :
    defectDegree S a ≤ 1 + 2*(M.filter (a ∈ ·)).card := by
  obtain ⟨hs,hp⟩ := mem_off.mp ha
  have hi : Separates (off S p q) (coord p q c) (coord q p c) :=
    fun _ ha _ hb he hf => g.distinct ha hb (Prod.ext he hf)
  have hc : (((ordinaryLines S).erase (line p q)).filter (a ∈ ·)).card = defectDegree S a := by
    rw [filter_erase,erase_eq_of_notMem (by simp [hp])]
    change (incidentLines S a 2).card = defectDegree S a
    have := incident_partition hs
    have := incident_partition_no_high hs g.small
    omega
  rw [← hc]
  rcases he with h|h
  · exact h.cap hs ha (erase_subset _ _) hh.subset g.columns hi (hh.horizontal _ ha)
  exact h.cap hs ha (erase_subset _ _) hh.subset g.rows hi.swap (hh.vertical _ ha)

theorem no_seven_in_fan (hm : 0 < m) (he : 2 * defects S = S.card + 6)
    (ha : a ∈ off S p q) (hd : 7 ≤ defectDegree S a) :
    ¬ Fan S (coord p q c) ((ordinaryLines S).erase (line p q)) a ∧
    ¬ Fan S (coord q p c) ((ordinaryLines S).erase (line p q)) a := by
  obtain ⟨M,hM,hb⟩ := g.two_marks hm he
  rw [← not_or]
  intro h
  have := g.fan_cap ha hM h
  have := card_filter_le M (a ∈ ·)
  omega

theorem seven_interior (hm : 0 < m) (he : 2 * defects S = S.card + 6)
    (ha : a ∈ off S p q) (hd : 7 ≤ defectDegree S a) :
    (∃ b ∈ off S p q, coord p q c b < coord p q c a) ∧
    (∃ b ∈ off S p q, coord p q c a < coord p q c b) ∧
    (∃ b ∈ off S p q, coord q p c b < coord q p c a) ∧
    (∃ b ∈ off S p q, coord q p c a < coord q p c b) := by
  obtain ⟨hx,hy⟩ := g.no_seven_in_fan hm he ha hd
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hn
    apply hx
    exact .inl fun b hb _ hl => (hn b (g.projection ha hb hl).1).lt_of_ne (g.projection ha hb hl).2.1
  · by_contra! hn
    apply hx
    refine .inr fun b hb _ hl => ?_
    simp only [Pi.neg_apply,neg_lt_neg_iff]
    exact (hn b (g.projection ha hb hl).1).lt_of_ne (g.projection ha hb hl).2.1.symm
  · by_contra! hn
    apply hy
    exact .inl fun b hb _ hl => (hn b (g.projection ha hb hl).1).lt_of_ne (g.projection ha hb hl).2.2
  by_contra! hn
  apply hy
  refine .inr fun b hb _ hl => ?_
  simp only [Pi.neg_apply,neg_lt_neg_iff]
  exact (hn b (g.projection ha hb hl).1).lt_of_ne (g.projection ha hb hl).2.2.symm

end LeafGrid
end Orchard.Wiring

#print axioms Orchard.Wiring.Fan.cap
#print axioms Orchard.Wiring.LeafGrid.fan_cap
#print axioms Orchard.Wiring.LeafGrid.no_seven_in_fan
#print axioms Orchard.Wiring.LeafGrid.seven_interior
