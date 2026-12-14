import Orchard.GridPacking
import Orchard.GridReadings
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The exact gap list of one grid pencil

The list consists of the actual costs of the nonterminal marks.
The two-reading bound at every short cost supplies the bins and
the finite codes used by the rounded scan.
-/

noncomputable section
open scoped Classical
open Finset OrchardPencil OrchardLosses

namespace Orchard.GridWalk

variable {G α : Type*} [AddCommGroup G] [DecidableEq α]
  {κ : G} {P : Finset G} {d : G → α} {t : ℕ}

variable (p : GridWalk P d)

def costs := p.gaps.toList.map fun m => (p.cost m:ℤ)

theorem costs_length : p.costs.length = p.gaps.card := by
  simp only [costs,List.length_map,length_toList]

theorem costs_total : total p.costs id = ((∑ m ∈ p.gaps, p.cost m : ℕ):ℤ) := by
  rw [costs,total,List.map_map,sum_map_toList,Nat.cast_sum]
  rfl

theorem at_cost (i : ℕ) :
    atCost p.costs i = ((p.gaps.filter fun m => p.cost m=i).card:ℤ) := by
  unfold atCost total costs
  rw [List.map_map,sum_map_toList]
  simp only [Function.comp_apply,Nat.cast_inj,sum_boole]

theorem cost_lower (i : ℤ) (hi : i ∈ p.costs) : 2 ≤ i := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
  have hm := mem_toList.mp hm
  have := p.positive _ hm false
  have := p.positive _ hm true
  unfold cost
  omega

theorem cost_sum (hc : CompletionClosed κ P) (hs : p.Separated κ) :
    2*total p.costs id + (p.last.card:ℤ) ≤ P.card := by
  rw [p.costs_total]
  exact_mod_cast p.packed hc hs

theorem marked_size : ((gridDirections P d).card:ℤ) = p.costs.length+(p.last.card:ℤ) := by
  rw [p.costs_length,← Nat.cast_add,p.gap_size]

variable [DecidableEq G]

theorem bins (hr : GridIntersections P d) (ht : 3*t ≤ P.card) :
    Bins p.costs 3 t := by
  refine ⟨p.cost_lower,?_⟩
  intro i hi hi'
  have hh := p.gap_bound (i := i.toNat) hr (by omega)
  have he := p.at_cost i.toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ i by omega)] at he
  rw [he]
  omega

/-- Enumerate the occupied labels of a codebook with one exterior
point, i-1 possible splits, and six slots per split. -/
theorem codes (hr : GridIntersections P d) (ht : 3*t ≤ P.card) :
    Codes p.costs [()] t := by
  refine ⟨p.cost_lower,?_⟩
  intro i hi hi'
  let R := (univ : Finset (Unit × Fin (i-1).toNat × Fin 6)).toList
  let n := (2*atCost p.costs i).toNat
  refine ⟨R.take n,(nodup_toList _).take,fun x _ => by simp,?_⟩
  have hh := (p.bins hr ht).bin i hi hi'
  have hn : 0 ≤ atCost p.costs i := by
    have he := p.at_cost i.toNat
    rw [Int.toNat_of_nonneg (show 0 ≤ i by omega)] at he
    rw [he]
    omega
  have hR : R.length = (i-1).toNat*6 := by
    unfold R
    simp only [length_toList,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
      one_mul]
  rw [List.length_take,hR]
  unfold n
  omega

theorem marked (hc : CompletionClosed κ P) (hs : p.Separated κ)
    (hr : GridIntersections P d) (ht : 3*t ≤ P.card) :
    Marked P.card t (gridDirections P d).card :=
  ⟨p.costs,p.last.card,by exact_mod_cast p.intervals,p.marked_size.le,
    p.cost_sum hc hs,p.codes hr ht⟩

end Orchard.GridWalk

#print axioms Orchard.GridWalk.cost_sum
#print axioms Orchard.GridWalk.bins
#print axioms Orchard.GridWalk.codes
#print axioms Orchard.GridWalk.marked
