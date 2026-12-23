import research.translation.ArcPatch
import research.translation.InteriorBudget
import research.translation.AuxiliaryCubic
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes

namespace Patch
open Mesh

abbrev R := ext2 (id : Patch → Patch)
theorem good : (sys id).Good R := xy_good _
def initial (j : Idx) : Fn Patch := X ^ (powers j).1 * Y ^ (powers j).2
theorem init_mem (j : Idx) : R (initial j) :=
  good.mul (good.pow (good.mul (good.const k) (u_mem id)) _)
    (good.pow (good.mul (good.const k) (v_mem id)) _)

theorem step (f : Fn Patch) (h : R f) :
    ∃ g, R g ∧ ∀ P : Patch, ∀ t ∈ P.domain, HasDerivAt (f P) (g P t*P.DX t) t := by
  have nz : (sys id).NZ DX := fun i t m => (i.up t m).ne'
  have d : (sys id).Rat DX := Family.Rat.mul (.const k) (rat_velocity id 0)
  have e : R (1 / DX) := ⟨0,⟨0,Family.Rat.div (.const (fun _ => 1)) d nz⟩⟩
  obtain ⟨g,b,c⟩ := good.diff h
  refine ⟨_,good.mul b e,?_⟩
  intro P t m
  change HasDerivAt _ (g P t * (1/P.DX t) * P.DX t) t
  rw [mul_assoc,one_div,inv_mul_cancel₀ (nz P t m),mul_one]
  exact c P t m

def nextJet (f : {f // R f}) : {f // R f} :=
  ⟨(step f f.property).choose,(step f f.property).choose_spec.1⟩

def jet (j : Idx) (n : ℕ) := nextJet^[n] ⟨initial j,init_mem j⟩

theorem jet_der (j : Idx) (n : ℕ) (P : Patch) (t) (ht : t ∈ P.domain) :
    HasDerivAt ((jet j n).val P) ((jet j (n+1)).val P t * P.DX t) t := by
  rw [jet,jet,Function.iterate_succ_apply']
  exact (step (jet j n).val (jet j n).property).choose_spec.2 _ _ ht

def Clean (P : Patch) (a b : ℝ) := ∀ j k, k ≤ 10 →
    Stable (Set.Ioo a b) ((jet j k).val P)

theorem jet_cuts : ∃ N : ℕ, ∀ P : Patch, ∃ s : Finset ℝ, s.card ≤ N ∧
    ∀ a b, Set.Ioo a b ⊆ P.domain → Clear (Ioo a b) s → P.Clean a b := by
  let J := Idx × Fin 11
  have splits (i : J) := good.split (jet i.1 i.2.val).property
  choose N s using splits
  refine ⟨∑ i, N i,fun P => ?_⟩
  choose t h e using fun i => s i P
  refine ⟨Finset.univ.biUnion t,Finset.card_biUnion_le.trans
    (sum_le_sum fun i _ => h i),?_⟩
  intro a b sub clear j k hk
  let i : J := (j,⟨k,by omega⟩)
  exact e i a b sub (clear.mono fun _ m => mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)

def Boxed (P : Patch) := PositiveMotion P.X P.DX P.a P.b ∧
    ∀ t ∈ P.domain, |P.X t| ≤ 1 ∧ |P.Y t| ≤ 1

variable {P : Patch} {a b : ℝ}

def graph (P : Patch) (a b : ℝ) (j : Idx) (n : ℕ) :=
  (jet j n).val P ∘ PositiveMotion.inverse P.X a b

theorem local_motion (p : P.Boxed) (sub : Set.Icc a b ⊆ Set.Icc P.a P.b)
    (u : Set.Ioo a b ⊆ P.domain) : PositiveMotion P.X P.DX a b :=
  ⟨p.1.cont.mono sub,fun _ h => p.1.deriv _ (u h),fun _ h => p.1.pos _ (u h)⟩

theorem graph_der (m : PositiveMotion P.X P.DX a b) (l : a < b)
    (u : Set.Ioo a b ⊆ P.domain) (j : Idx) (k : ℕ) :
    ∀ y ∈ Ioo (P.X a) (P.X b), HasDerivAt (P.graph a b j k) (P.graph a b j (k+1) y) y := by
  intro y hy
  have n := m.inv_inside l.le hy
  have d := (jet_der j k _ _ (u n)).comp y (m.inv_deriv l.le hy)
  rw [mul_assoc,mul_inv_cancel₀ (m.pos _ n).ne',mul_one] at d
  exact d

theorem graph_bound (p : P.Boxed) (m : PositiveMotion P.X P.DX a b) (l : a < b)
    (u : Set.Ioo a b ⊆ P.domain) (c : P.Clean a b) (j : Idx) (k : ℕ) (hk : k ≤ 9)
    {y r : ℝ} (hr : 0 < r) (inside : radius (P.X a) (P.X b) y r) :
    |P.graph a b j k y| ≤ (4096/r)^k := by
  refine budget (F := P.graph a b j) ?_ (fun n _ => graph_der m l u j n) ?_ hk hr inside
  · intro x hx
    let t := PositiveMotion.inverse P.X a b x
    obtain ⟨a₁,a₂⟩ := p.2 _ (u (m.inv_inside l.le hx))
    change |P.X t ^ (powers j).1 * P.Y t ^ (powers j).2| ≤ _
    rw [abs_mul,abs_pow,abs_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) a₁) (by positivity)).trans
      (by rw [one_mul];exact pow_le_one₀ (abs_nonneg _) a₂)
  intro n _ h
  apply monotone (graph_der m l u j n) (fun x hx =>
    (graph_der m l u j (n+1) x hx).continuousAt.continuousWithinAt)
  exact (c j (n+1) (by omega)).imp
    (fun w x hx => w _ (m.inv_inside l.le hx)) (fun w x hx => w _ (m.inv_inside l.le hx))

end Patch

end Orchard.ZeroCount
