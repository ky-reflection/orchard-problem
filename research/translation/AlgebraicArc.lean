import research.translation.UnitArcShift
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open Set Topology
open RealRows.TheoremC.Spectrum.Shift
variable {x : ℝ → Pt K} {a b t : ℝ}

theorem read_coeff (p : PencilAxes K) (h : UnitPath x a b) (ht : t ∈ Ico a b)
    (r : p.profile.FunctionField) :
    p.readAt h ht (C r) = p.coeffAt h ht r := eval₂_C _ _

theorem read_X (p : PencilAxes K) (h : UnitPath x a b) (ht : t ∈ Ico a b) :
    p.readAt h ht X = ((fun s : ℝ => t+s) : RightRing) := eval₂_X _ _

theorem shifted_eval (p : PencilAxes K) (h : UnitPath x a b) (ha : a < b) (ht : t ∈ Ico a b)
    (F : (p.profile.FunctionField)[X]) :
    p.readAt h (left_mem_Ico.mpr ha)
        ((transport (p.move (x a) (x t)).symm (p.scalar (a-t))).symm F) =
      p.readAt h ht F := by
  let τ := transport (p.move (x a) (x t)).symm (p.scalar (a-t))
  have e : (p.readAt h ht).comp τ.toRingHom = p.readAt h (left_mem_Ico.mpr ha) := by
    apply Polynomial.ringHom_ext
    · intro c
      change p.readAt h ht (taylor _ (Polynomial.map _ (C c))) = _
      rw [Polynomial.map_C,taylor_C,read_coeff,read_coeff]
      have r := p.coeff_shift h ha ht ((p.move (x a) (x t)).symm c)
      rw [RingEquiv.apply_symm_apply] at r
      exact r.symm
    change p.readAt h ht (taylor _ (Polynomial.map _ X)) = _
    rw [Polynomial.map_X,taylor_X,map_add,read_X,read_coeff,read_scalar,read_X]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun s => (show t+s+(a-t) = a+s by ring)
  rw [← e,RingHom.comp_apply]
  exact congrArg (p.readAt h ht) (τ.apply_symm_apply F)

/-- Interior marks on a real unit-speed cubic arc. A relation need
only hold on a right neighbourhood of each mark. The reference time
need not itself be a grid site. -/
theorem algebraic_marks (p : PencilAxes K) (h : UnitPath x a b) (ha : a < b)
    {B : Finset (Pt K)} (closed : GridClosed B) (s : Finset ℝ)
    (inside : ∀ t ∈ s, t ∈ Ico a b) (site : ∀ t ∈ s, x t ∈ B)
    (F : (p.profile.FunctionField)[X]) (ne : F ≠ 0)
    (eq : ∀ t, ∀ ht : t ∈ s, p.readAt h (inside t ht) F = 0) :
    s.card ≤ F.natDegree := by
  let _ : CharZero p.profile.FunctionField := charZero_of_inj_zero fun n hn =>
    (Nat.cast_eq_zero (R := ℝ)).mp (p.scalar.injective (by rw [map_natCast,map_zero,hn]))
  let L := p.readAt h (left_mem_Ico.mpr ha)
  apply ideal_bound ne (fun t => (p.move (x a) (x t)).symm) (fun t => p.scalar (a-t))
    _ _ _ (RingHom.ker L)
  · intro bad
    have u : (1 : (p.profile.FunctionField)[X]) ∈ RingHom.ker L := by rw [bad]; trivial
    exact one_ne_zero ((map_one L).symm.trans (RingHom.mem_ker.mp u))
  · intro t ht
    exact RingHom.mem_ker.mpr ((p.shifted_eval h ha (inside t ht) F).trans (eq t ht))
  · intro t _ u _ e
    exact sub_right_injective (p.scalar.injective e)
  · exact fun _ _ _ _ => p.move_scalar _ _ _
  intro t ht u hu
  exact ⟨B.card,Finset.card_pos.mpr ⟨_,site t ht⟩,
    p.periodic_move (x a) closed (site t ht) (site u hu)⟩

#print axioms algebraic_marks

end Orchard.ProjectiveCubic.PencilAxes
