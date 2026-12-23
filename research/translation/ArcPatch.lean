import research.translation.UniformCubic
import research.translation.ProjectionMesh
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes

/-- A pair of actual signed primitives. The scale is chosen later. -/
structure Patch where
  curve : Curve
  p : PencilAxes curve
  a : ℝ
  b : ℝ
  reg : ∀ t ∈ Ioo a b, 0 < p.profile.discr.eval t
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ∀ t ∈ Ioo a b, HasDerivAt u (p.motion p.profile.lower t) t
  dv : ∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t
  k : ℝ
  kn : k ≠ 0
  up : ∀ t ∈ Ioo a b, 0 < k * p.motion p.profile.lower t

namespace Patch
variable {ι : Type} (T : ι → Patch)

def sys : Family ι := ⟨fun i => (T i).p.profile,fun i => (T i).a,fun i => (T i).b,fun i => (T i).reg⟩
def U : Fn ι := fun i => (T i).u
def V : Fn ι := fun i => (T i).v
def dU : Fn ι := fun i => (T i).p.motion (T i).p.profile.lower
def dV : Fn ι := fun i => (T i).p.motion (T i).p.profile.upper
def velocity (j : Three) : Fn ι :=
  let W := sys T
  Family.K (fun i => 3*(T i).p.polynomial.lead*
    Homogeneous.det (T i).p.U (T i).p.V (T i).p.E) /
    (W.root j ^ 2 - Family.V fun i => (W.p i).P)

theorem rat_velocity (j : Three) : (sys T).Rat (velocity T j) :=
  Family.Rat.div (.const _) (((Family.Rat.root j).pow 2).sub (Family.Rat.P _))
    (fun i t h => (((sys T).roots_simple j i).2 t h).2)

def ext1 := Family.Adj (sys T).Rat (U T)
def ext2 := Family.Adj (ext1 T) (V T)
theorem x_good : (sys T).Good (ext1 T) :=
  (Family.good_rat _).adjoin (x := U T) (dx := dU T)
    (rat_velocity T 0) (fun i => (T i).du)

theorem xy_good : (sys T).Good (ext2 T) :=
  (x_good T).adjoin (x := V T) (dx := dV T)
    ⟨0,rat_velocity T 2⟩ (fun i => (T i).dv)

theorem u_mem : ext2 T (U T) := ⟨0,(Family.good_rat _).self _⟩
theorem v_mem : ext2 T (V T) := (x_good T).self _

def domain (P : Patch) := Set.Ioo P.a P.b
def X (P : Patch) (t : ℝ) := P.k*P.u t
def Y (P : Patch) (t : ℝ) := P.k*P.v t
def DX (P : Patch) (t : ℝ) := P.k*P.p.motion P.p.profile.lower t

theorem split_all :
    ∃ N : ℕ, ∀ (P : Patch) (c : Box 4 → ℝ), ∃ s : Finset ℝ, s.card ≤ N ∧
      Cuts P.domain (fun t => sample c (P.u t) (P.v t)) s := by
  let T := Prod.fst (α := Patch) (β := Box 4 → ℝ)
  have r := xy_good T
  obtain ⟨N,k⟩ := r.split (r.samples (u_mem T) (v_mem T) Prod.snd)
  exact ⟨N,fun P c => k (P,c)⟩

theorem marked_bound :
    ∃ N : ℕ, ∀ (P : Patch) (B : Finset (Pt P.curve)), GridClosed B →
    ∀ A : Bi, A.totalDegree ≤ 3 → A ≠ 0 → ∀ s : Finset ℝ,
      (∀ t ∈ s, t ∈ P.domain) → (∀ t ∈ s, P.p.Marked B t) →
      (∀ t ∈ s, MvPolynomial.eval (xy (P.X t) (P.Y t)) A = 0) → s.card ≤ N := by
  obtain ⟨n,H⟩ := split_all
  refine ⟨n+(n+1)*770,?_⟩
  intro P B cl A deg ne s sub marks eq
  obtain ⟨c,hc,e⟩ := rescale A
    (fun i => Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans deg)) ne P.kn
  obtain ⟨d,m,cut⟩ := H P c
  apply le_trans (partition_bound isOpen_Ioo ordConnected_Ioo sub d 770 ?_)
  · omega
  intro a b u v F f r
  rcases cut a b u v with z|z
  · exact P.p.projection_rigidity cl (fun t ht => P.reg _ (u ht)) (fun t ht => P.du _ (u ht))
      (fun t ht => P.dv _ (u ht)) (fit_build c) hc
      (fun t ht => (sample_eq _ _ _).trans (z _ ht)) F r (fun _ h => marks _ (f h))
  have empty : F = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    apply z _ (r _ ht)
    exact ((e (P.u t) (P.v t)).trans (sample_eq _ _ _)).symm.trans (eq _ (f ht))
  simp [empty]
end Patch

end Orchard.ZeroCount
