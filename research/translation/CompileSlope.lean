import research.translation.EliminationEval
import research.translation.SlopeInvariant
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open RealRows.TheoremC.Spectrum.Elim
open Topology Set
variable {x : ℝ → Pt K} {a b t : ℝ}

def compileTest (p : PencilAxes K) (c : Small → ℝ) :=
  enc (fun i => p.substitute (row c i))

theorem compile_ne (h : Transcendental ℝ p.invSlope) {c : Small → ℝ}
    (ne : ∃ i, c i ≠ 0) : p.compileTest c ≠ 0 := by
  obtain ⟨⟨i,j⟩,m⟩ := ne
  intro e
  have a := enc_coeff (fun k => p.substitute (row c k)) i
  rw [← compileTest,e,coeff_zero] at a
  have z : row c i = 0 := substitute_inj h (a.symm.trans (map_zero _).symm)
  have r := enc_coeff (fun k => c (i,k)) j
  rw [← row,z,coeff_zero] at r
  exact m r.symm

theorem compile_read (p : PencilAxes K) (hn : p.profile.P ≠ 0) (h : UnitPath x a b)
    (ht : t ∈ Ico a b) (c : Small → ℝ) :
    p.readAt h ht (p.compileTest c) =
      ((fun s : ℝ => test c (t+s) (p.slopeValue (x (t+s)))) : RightRing) := by
  unfold compileTest enc test
  rw [map_sum]
  simp only [map_mul,read_coeff,map_pow,read_X,coeffAt,RingHom.comp_apply,p.substitution hn]
  let f := fun (i : Fin 129) (s : ℝ) => (row c i).eval (p.slopeValue (x (t+s))) * (t+s)^i.val
  change (∑ i, Germ.coeRingHom (𝓝[>] (0:ℝ)) (f i)) = _
  rw [← map_sum]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun s => Finset.sum_apply _ _ _

theorem compiled_marks (p : PencilAxes K) (h : UnitPath x a b) (ha : a < b)
    {B : Finset (Pt K)} (closed : GridClosed B) (s : Finset ℝ)
    (inside : ∀ t ∈ s, t ∈ Ioo a b) (site : ∀ t ∈ s, x t ∈ B)
    (hn : p.profile.P ≠ 0) (tr : Transcendental ℝ p.invSlope)
    (T : Finset (Small → ℝ)) (ne : ∀ c ∈ T, ∃ i, c i ≠ 0)
    (eq : ∀ t ∈ Ioo a b, ∃ c ∈ T, test c t (p.slopeValue (x t)) = 0) :
    s.card ≤ T.card * 128 := by
  let F := ∏ c ∈ T, p.compileTest c
  have nz := fun c hc => compile_ne tr (ne c hc)
  have deg : F.natDegree ≤ T.card * 128 := by
    rw [show F = ∏ c ∈ T, p.compileTest c from rfl,natDegree_prod _ _ nz]
    exact Finset.sum_le_card_nsmul _ _ _ (fun c _ => enc_degree _)
  refine (p.algebraic_marks h ha closed s (fun t ht => Ioo_subset_Ico_self (inside t ht)) site
    F (Finset.prod_ne_zero_iff.mpr nz) ?_).trans deg
  intro t ht
  rw [show F = ∏ c ∈ T, p.compileTest c from rfl,map_prod]
  simp only [compile_read p hn]
  let f := fun c (r : ℝ) => test c (t+r) (p.slopeValue (x (t+r)))
  change (∏ c ∈ T, Germ.coeRingHom (𝓝[>] (0:ℝ)) (f c)) = _
  rw [← map_prod]
  apply Germ.coe_eq.mpr
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (inside t ht).2)] with r hr
  obtain ⟨c,hc,zero⟩ := eq (t+r) ⟨(inside t ht).1.trans (lt_add_of_pos_right _ hr.1),
    by linarith [hr.2]⟩
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero hc zero

end Orchard.ProjectiveCubic.PencilAxes
