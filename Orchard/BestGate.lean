import Orchard.GateAntipode
import Orchard.SweepMirror
import Orchard.SweepReverse
import Orchard.SweepLocal
import Orchard.DualSweep

/-!
# Four directed sweeps and their antipodes

For a gap whose two central chambers are good, each endpoint is
represented by a distinct noncentral side. The two traversal orders
charge the two endpoint tests. The opposite choice of chamber bank
uses a disjoint list of positive chambers. Passing to the antipodes
then accounts for a factor of eight.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (gapCost)

variable {S : Finset Point} {p : Point} {i : ℕ}

namespace Sweep

variable (w : Sweep S p)

def missed : ℕ := gapCost w.m (fun i => Gate S (w.A i) p (w.L (i+1)))

private def loss (S A : Finset Point) (p : Point) (l : Set Point) : ℕ :=
  if ¬ Gate S A p l then 1 else 0

private theorem sum_right :
    w.missed = ∑ i ∈ Finset.range (w.m-1), loss S (w.A i) p (w.L (i+1)) := by
  rw [missed,gapCost,card_eq_sum_ones,sum_filter]
  rfl

private theorem sum_left :
    w.reverse.missed = ∑ i ∈ Finset.range (w.m-1), loss S (w.A i) p (w.L i) := by
  rw [sum_right,show w.reverse.m = w.m from rfl]
  apply sum_bij (fun i _ => w.m-2-i)
  · intro i hi
    rw [mem_range] at hi ⊢
    omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨w.m-2-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    change loss S (w.A (w.m-2-i)) p (w.L (w.m-1-(i+1))) = _
    rw [show w.m-1-(i+1) = w.m-2-i by omega]

private theorem two_ends (hi : i+1 < w.m) :
    loss S (w.A i) p (w.L (i+1)) + loss S (w.A i) p (w.L i) ≤ gateLoad S (w.A i) p := by
  by_cases hg : Good S (w.A i) ∧ Good S (flip (w.A i) p)
  · have hp := (w.wall i hi).2
    have ha := w.line i (by omega)
    have hb := w.line (i+1) hi
    have ht : Patch S (w.A i) 0 := hg.1
    obtain ⟨x,_,hx,he,hx'⟩ := endpoint ht hp ha.1 ha.2 (w.left i hi)
    obtain ⟨y,_,hy,hf,hy'⟩ := endpoint ht hp hb.1 hb.2 (w.right i hi)
    have hne : x ≠ y := by
      intro h
      subst y
      exact w.distinct i (i+1) (by omega) hi (by omega) (he.symm.trans hf)
    let U := (((sides S (w.A i)).erase p).filter fun t => ¬ Gate S (w.A i) p (Orchard.line p t))
    have h₁ (h : ¬ Gate S (w.A i) p (w.L i)) : x ∈ U :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hx.pq.symm,hx'⟩,by rwa [he]⟩
    have h₂ (h : ¬ Gate S (w.A i) p (w.L (i+1))) : y ∈ U :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hy.pq.symm,hy'⟩,by rwa [hf]⟩
    have hU : gateLoad S (w.A i) p = U.card := by rw [gateLoad,ite_eq_left hg]
    rw [hU,loss,loss]
    split
    · next h =>
        split
        · next h' => exact one_lt_card.mpr ⟨x,h₁ h',y,h₂ h,hne⟩
        · exact card_pos.mpr ⟨y,h₂ h⟩
    · split
      · next h => exact card_pos.mpr ⟨x,h₁ h⟩
      · exact Nat.zero_le _
  · rw [gateLoad,ite_eq_right hg,loss,loss]
    split_ifs <;> decide

private def used (w : Sweep S p) : Finset (Finset Point) :=
  (Finset.range (w.m-1)).image w.A

private theorem used_subset : w.used ⊆ positiveSides S p := by
  intro A ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hi' : i+1 < w.m := by have := mem_range.mp hi; omega
  exact mem_filter.mpr ⟨mem_filter.mpr (w.wall i hi'),w.fixed i hi'⟩

private theorem two_orders :
    w.missed + w.reverse.missed ≤ ∑ A ∈ w.used, gateLoad S A p := by
  have hi : Set.InjOn w.A ↑(Finset.range (w.m-1)) := by
    intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact w.inj i j (by omega) (by omega) he
  rw [w.sum_right,w.sum_left,← sum_add_distrib,used,sum_image hi]
  apply sum_le_sum
  intro i hm
  exact w.two_ends (by have := mem_range.mp hm; omega)

theorem four_orders :
    w.missed + w.reverse.missed + (w.mirror.missed + w.mirror.reverse.missed) ≤
      ∑ A ∈ positiveSides S p, gateLoad S A p := by
  have hd : Disjoint w.used w.mirror.used := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    have := mem_range.mp hi
    have hj' : j < w.m-1 := mem_range.mp hj
    exact w.disjoint_mirror (by omega) (by omega) he.symm
  apply le_trans (Nat.add_le_add w.two_orders w.mirror.two_orders)
  rw [← sum_union hd]
  exact sum_le_sum_of_subset (union_subset w.used_subset w.mirror.used_subset)

end Sweep

theorem best_gate (hp : p ∈ S) :
    ∃ w : Sweep S p, 8*gapCost w.m (fun i => Gate S (w.A i) p (w.L (i+1))) ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), gateLoad S A p := by
  obtain ⟨w⟩ := sweep_exists hp
  by_contra hn
  have hf (u : Sweep S p) : ¬ 8*u.missed ≤
      ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), gateLoad S A p :=
    fun h => hn ⟨u,h⟩
  have := hf w
  have := hf w.reverse
  have := hf w.mirror
  have := hf w.mirror.reverse
  have := w.four_orders
  have := positive_load S p
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.four_orders
#print axioms Orchard.Dual.best_gate
