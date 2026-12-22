import Orchard.PencilGaps
import Orchard.GridTotal

/-!
# Projection by the mean value argument

For disjoint intervals the gap bound holds at every positive cost.
A single list of costs therefore works for every threshold. The
finite-site inequality may be supplied by the three half-open walks.
-/

noncomputable section
open scoped Classical
open Finset OrchardLosses OrchardPencil

namespace Orchard

variable {α : Type*} {M : Finset α} {j : α → Bool → ℕ} {p : PencilProfile}

def pencilCosts (M : Finset α) (j : α → Bool → ℕ) :=
  M.toList.map fun m => ((j m false+j m true:ℕ):ℤ)

theorem PencilGaps.bins (g : PencilGaps p M j) (t : ℤ) : Bins (pencilCosts M j) 3 t := by
  constructor
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
    have h₁ := g.positive _ (mem_toList.mp hm) false
    have h₂ := g.positive _ (mem_toList.mp hm) true
    omega
  intro i hi _
  let n := i.toNat
  have hn : (n:ℤ) = i := Int.toNat_of_nonneg (by omega)
  have h₁ : atCost (pencilCosts M j) n =
      ((M.filter fun m => j m false+j m true=n).card:ℤ) := by
    unfold atCost total pencilCosts
    rw [List.map_map,sum_map_toList]
    simp only [Function.comp_apply,Nat.cast_inj,sum_boole]
  rw [← hn,h₁]
  have := g.cost_bound n
  omega

theorem PencilGaps.total {h r T : ℕ} (g : PencilGaps p M j) (t : ℤ)
    (hr : r ≤ 3) (hm : T ≤ M.card+r)
    (hc : 2*(∑ m ∈ M, (j m false+j m true))+r ≤ h) : GridTotal h 1 t T := by
  refine ⟨pencilCosts M j,r,Int.natCast_nonneg _,by omega,?_,?_,?_⟩
  · rw [pencilCosts,List.length_map,length_toList]
    omega
  · have he : OrchardLosses.total (pencilCosts M j) id =
        ((∑ m ∈ M, (j m false+j m true):ℕ):ℤ) := by
      rw [pencilCosts,OrchardLosses.total,List.map_map,sum_map_toList,Nat.cast_sum]
      rfl
    rw [he,one_mul]
    exact_mod_cast hc
  rw [mul_one]
  exact g.bins t

theorem GridWalk.mean_total {G : Type*} [AddCommGroup G] [DecidableEq α]
    {κ : G} {P : Finset G} {d : G → α} (w : GridWalk P d)
    (hc : CompletionClosed κ P) (hs : w.Separated κ) (g : PencilGaps p w.gaps w.jump) (t : ℤ) :
    GridTotal P.card 1 t (gridDirections P d).card :=
  g.total t w.intervals w.gap_size.ge (w.packed hc hs)

end Orchard

#print axioms Orchard.PencilGaps.bins
#print axioms Orchard.PencilGaps.total
#print axioms Orchard.GridWalk.mean_total
