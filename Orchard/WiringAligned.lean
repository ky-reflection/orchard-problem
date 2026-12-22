import Orchard.WiringSharpParity
import Orchard.AxisEvents
import Orchard.WiringSharp

/-!
# Aligned double fibres at the end of two sweeps

A diagonal fibre of two wires starting in an even position fills
one whole slot. Both sweeps towards this diagonal must finish with
an ascent in that slot. If all three ascent bounds are sharp, the
two inner event parities cancel.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {α : Type} {T : Finset α} {X Y Z : α → ℝ} {v : ℕ → α} {J : Finset ℕ}
  {m s t : ℕ}

def Aligned (T : Finset α) (Z : α → ℝ) (J : Finset ℕ) : Prop :=
  ∀ i ∈ J, 2*i+1 < T.card ∧ ∀ U : α → ℝ, ∀ v, Indexed T (Before Z U) v →
    Z (v (2*i)) = Z (v (2*i+1))

def slotSet (m : ℕ) (X : α → ℝ) (v : ℕ → α) :=
  (range m).filter fun i => X (v (2*i)) < X (v (2*i+1))

theorem slotSet_card (m : ℕ) (X : α → ℝ) (v : ℕ → α) :
    (slotSet m X v).card = ascents m X v := by
  rw [slotSet,card_eq_sum_ones,sum_filter]
  rfl

theorem slotSet_even (m : ℕ) (X : α → ℝ) (v : ℕ → α) :
    ((slotSet m X v).filter fun i => i%2 = 0).card = evenSlots m X v := by
  rw [slotSet,card_eq_sum_ones,sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold up
  split_ifs <;> rfl

theorem Aligned.subset (h : Aligned T Z J) (ht : T.card = 2*m)
    (hv : Indexed T (Before Z X) v) : J ⊆ slotSet m X v := by
  intro i hi
  obtain ⟨hb,he⟩ := h i hi
  have hf := (hv.order (2*i) (by omega) (2*i+1) hb).mpr (by omega)
  have hg := he X v hv
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold Before at hf; grind⟩

theorem Sortable.aligned_parity [DecidableEq α] (hs : Sortable T (Before Z X) (Before X Z) s t)
    (ht : T.card = 2*m) (hm : 0 < m) (hi : Separates T X Z) (hx : Twice T X)
    (ha : Aligned T Z J) :
    J.card ≤ 2*s ∧ (J.card = 2*s →
      (J.filter fun i => i%2 = 0).card % 2 = (s+t) % 2) := by
  obtain ⟨w,hw,he,hp⟩ := hs.sharp_parity ht hm hi hx
  have hu := ha.subset ht hw
  have hv := card_le_card hu
  rw [slotSet_card] at hv
  refine ⟨hv.trans he,fun hc => ?_⟩
  have heq := eq_of_subset_of_card_le hu (by rw [slotSet_card]; omega)
  rw [heq,slotSet_even]
  exact hp (by omega)

theorem Sortable.doubled_parity [DecidableEq α] (hs : Sortable T (Before Y X) (Before X Y) s t)
    (ht : T.card = 2*m) (hm : 0 < m) (hi : Separates T X Y) (hx : Twice T X) (hy : Twice T Y) :
    m ≤ 2*s ∧ (m = 2*s → (∑ i ∈ range m, if i%2 = 0 then 1 else 0) % 2 = (s+t) % 2) := by
  obtain ⟨w,hw,he,hp⟩ := hs.sharp_parity ht hm hi hx
  rw [hw.finish ht hy] at he hp
  rw [hw.evenSlots_finish ht hy] at hp
  exact ⟨he,hp⟩

section Plane

variable {T S : Finset Point} {X Y : Point → ℝ} {p q r c : Point} {u : ℝ}

theorem ExactChart.aligned_budget (h : ExactChart T T X Y)
    (ht : T.card = 2*m) (hm : 0 < m) (hx : Twice T X) (hy : Twice T Y)
    (ha : Aligned T (X+Y) J) :
    let s := (outerSector T X Y).card + innerCount T X Y
    m + 2*J.card ≤ 2*s ∧ (m + 2*J.card = 2*s →
      (∑ i ∈ range m, if i%2 = 0 then 1 else 0) % 2 = (s+sectorTriples T X Y) % 2) := by
  obtain ⟨hu,hu'⟩ := h.opposite.sortable.doubled_parity ht hm h.opposite.distinct hx.neg hy
  obtain ⟨hv,hv'⟩ := h.add_right.sortable.aligned_parity ht hm h.add_right.distinct hx ha
  have hb := h.add_left.transpose.sortable.aligned_parity ht hm h.add_left.transpose.distinct hy ha
  rw [crossings_transpose T T (X+Y) Y 2,crossings_transpose T T (X+Y) Y 3] at hb
  obtain ⟨hw,hw'⟩ := hb
  dsimp only [outerSector,innerCount,toDiagonal,fromDiagonal,sectorTriples]
  refine ⟨by omega,fun he => ?_⟩
  have := hu' (by omega)
  have := hv' (by omega)
  have := hw' (by omega)
  omega

theorem ArcGrid.aligned_budget (g : ArcGrid S p q r c u m) (hm : 0 < m)
    (ha : Aligned (off S p q) (axisX p q c u + axisY p q c u) J) :
    m + 2*J.card + 2*(incidentLines S r 2).card ≤ 2*(ordinaryLines S).card ∧
    (m + 2*J.card + 2*(incidentLines S r 2).card = 2*(ordinaryLines S).card →
      (∑ i ∈ range m, if i%2 = 0 then 1 else 0) % 2 =
        ((incidentLines S r 2).card / 2) % 2) := by
  obtain ⟨hu,he⟩ := g.chart.aligned_budget g.size hm g.horizontal g.vertical ha
  have := g.ordinary_count
  refine ⟨by omega,fun hh => ?_⟩
  have := he (by omega)
  have ht := g.triple_count
  rw [Nat.mul_assoc 4 m m] at ht
  omega

theorem ArcGrid.no_two_aligned (g : ArcGrid S p q r c u 8)
    (ho : (ordinaryLines S).card = 12) (hd : (incidentLines S r 2).card = 6)
    (ha : Aligned (off S p q) (axisX p q c u + axisY p q c u) J) : J.card ≤ 1 := by
  obtain ⟨hu,he⟩ := g.aligned_budget (by decide) ha
  by_contra! h
  have hp := he (by omega)
  rw [hd] at hp
  exact (by decide : ¬ (∑ i ∈ range 8, if i%2 = 0 then 1 else 0) % 2 = (6/2 : ℕ) % 2) hp

end Plane
end Orchard.Wiring

#print axioms Orchard.Wiring.Sortable.aligned_parity
#print axioms Orchard.Wiring.ArcGrid.aligned_budget
#print axioms Orchard.Wiring.ArcGrid.no_two_aligned
