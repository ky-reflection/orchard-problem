import research.translation.PencilTail
import research.translation.FiniteShift
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift chord det)
namespace Spectrum
variable {S A E : Finset Point} {H K : Finset Homogeneous} {p : Point} {l : Set Point}

open OrchardPencil OrchardLosses

/-- A countermodel to the compression into GridTotal alone. No assertion
of realizability by sites or by an ordered real pencil is made. -/
theorem grid_barrier (q : ℕ) (hq : 0 < q) (t : ℤ) :
    GridTotal (5*(q:ℤ)^3) 1 t ((q:ℤ)^2+1) := by
  let T : Finset (Fin q × Fin q) := univ
  let cost := fun a : Fin q × Fin q => (q:ℤ)+1+a.1.val
  let L := T.toList.map cost
  have c : T.card = q^2 := by simp [T,pow_two]
  have size : (L.length:ℤ) = (q:ℤ)^2 := by
    unfold L
    rw [List.length_map,length_toList,c,Nat.cast_pow]
  refine ⟨L,1,by decide,by decide,by omega,?_,?_,?_⟩
  · have u : total L id ≤ (q:ℤ)^2 * (2*q) := by
      rw [total,List.map_map,sum_map_toList]
      apply le_trans (sum_le_card_nsmul _ _ (2*(q:ℤ)) (by
        intro a _
        simp only [Function.comp_apply,id_eq,cost]
        have := a.1.isLt
        omega))
      rw [nsmul_eq_mul,c,Nat.cast_pow]
    have z : 1 ≤ (q:ℤ)^3 := one_le_pow₀ (by omega)
    linarith
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    unfold cost
    omega
  intro i hi _
  rw [atCost,total,List.map_map,sum_map_toList]
  simp only [Function.comp_apply,sum_boole]
  let U := T.filter fun a => cost a = i
  change (U.card:ℤ) ≤ _
  by_cases h : U.Nonempty
  · obtain ⟨a,ha⟩ := h
    have lo := (mem_filter.mp ha).2
    have b : U.card ≤ (univ : Finset (Fin q)).card := by
      apply card_le_card_of_injOn Prod.snd (fun x _ => mem_univ _)
      intro x hx y hy e
      have ex := (mem_filter.mp hx).2
      have ey := (mem_filter.mp hy).2
      exact Prod.ext (Fin.ext (by unfold cost at ex ey; omega)) e
    rw [card_univ,Fintype.card_fin] at b
    unfold cost at lo
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

theorem many_grid_barrier (q : ℕ) (hq : 0 < q) (t : ℤ) :
    GridTotal (5*(q:ℤ)^3) q t ((q:ℤ)*(q^2+1)) := by
  simpa using GridTotal.family (univ : Finset (Fin q)) (fun _ => (q:ℤ)^2+1)
    (fun _ _ => grid_barrier q hq t)

end Spectrum
end Orchard.RealRows.TheoremC
