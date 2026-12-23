import research.translation.BandHoles
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

/-- The three terms in correction, with the holes as input. The tangent
count is on the retained set and counts arrows into the holes. -/
structure Counts {M : ℕ} [NeZero M] (R : Finset (ZMod M)) (r q t f : ℕ) : Prop where
  size : R.card = r
  missing : (missingPairs 0 R).card = q
  tangents : ((univ \ R) \ tangentPoints 0 (univ \ R)).card = t
  flex : (flexes 0 (univ \ R)).card = f

theorem unit {a m : ℕ} (c : Nat.Coprime a m) : IsUnit (a : ZMod m) := by
  rw [← ZMod.coe_unitOfCoprime a c]
  exact Units.isUnit _

theorem no_flex {m : ℕ} (c : Nat.Coprime 3 m) {x : ZMod m}
    (h : 0 - (x+x) = x) : x = 0 := by
  apply (unit c).mul_left_cancel
  push_cast
  rw [mul_zero]
  rw [sub_eq_iff_eq_add] at h
  linear_combination -h

theorem arrow {m : ℕ} [NeZero m] (R : Finset (ZMod m)) (x : ZMod m) :
    x ∈ (univ \ R) \ tangentPoints 0 (univ \ R) ↔ x ∉ R ∧ -(x+x) ∈ R := by
  constructor
  · intro h
    obtain ⟨p,n⟩ := Finset.mem_sdiff.mp h
    refine ⟨(Finset.mem_sdiff.mp p).2,?_⟩
    by_contra b
    exact n (mem_filter.mpr ⟨p,by rw [zero_sub]; exact mem_sdiff.mpr ⟨mem_univ _,b⟩⟩)
  rintro ⟨a,b⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a⟩,fun h => ?_⟩
  have t := (mem_sdiff.mp (mem_filter.mp h).2).2
  rw [zero_sub] at t
  exact t b

/-- Model A. The hole set is the kernel of reduction modulo w+2.
The only nonzero residue with twice its value zero is (w+2)/2. -/
theorem subgroup {w : ℕ} (hw : 0 < w) (even : w%2 = 0) (tri : w%3 = 0)
    [NeZero (w*(w+2))] :
    ∃ R : Finset (ZMod (w*(w+2))), 0 ∈ R ∧ CompletionClosed 0 R ∧ Counts R w 0 w 0 := by
  let M := w*(w+2)
  have u : w+2 ∣ M := dvd_mul_left _ _
  let g := ZMod.castHom u (ZMod (w+2))
  let R := univ.filter fun x : ZMod M => g x = 0
  have mem (x) : x ∈ R ↔ g x = 0 := by simp [R]
  have c : Nat.Coprime 3 (w+2) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show (w+2)%3 = 2 by omega]
    decide
  have cl : CompletionClosed 0 R := by
    intro x hx y hy
    rw [mem,map_sub,map_add,map_zero,(mem x).mp hx,(mem y).mp hy]; simp
  have card (z : ZMod (w+2)) : (univ.filter fun x : ZMod M => g x = z).card = w :=
    (Band.fibre u z).trans (Nat.mul_div_cancel _ (by omega))
  refine ⟨R,(mem 0).mpr (map_zero _),cl,card 0,?_,?_,?_⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b,t⟩ := mem_missingPairs.mp hx
    exact t (cl _ a _ b)
  · let j := (w+2)/2
    have hj : j+j = w+2 := by unfold j;omega
    have lt : j < w+2 := by omega
    have eq : ((univ \ R) \ tangentPoints 0 (univ \ R)) =
        univ.filter fun x => g x = (j : ZMod (w+2)) := by
      ext x
      rw [arrow,mem,mem,map_neg,map_add,neg_eq_zero,mem_filter,and_iff_right (mem_univ _)]
      constructor
      · rintro ⟨n,e⟩
        have a : w+2 ∣ (g x).val+(g x).val := by
          rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,e]
        rcases Second.small_multiple (g x).val_lt a with z|z
        · exact (n (ZMod.val_injective _ (by rw [z,ZMod.val_zero]))).elim
        exact ZMod.val_injective _ (by rw [ZMod.val_natCast_of_lt lt]; omega)
      intro h
      rw [h]
      constructor
      · intro e
        have a := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt lt,ZMod.val_zero] at a
        omega
      rw [← Nat.cast_add,hj,ZMod.natCast_eq_zero_iff]
    rw [eq,card]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a,b⟩ := mem_flexes.mp hx
  apply (mem_sdiff.mp a).2
  apply (mem x).mpr
  apply no_flex c
  simpa only [map_sub,map_zero,map_add] using congrArg g b

end Spectrum.Collision
end Orchard.RealRows.TheoremC
