import research.translation.GraphJets
import research.translation.ScaleCells
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes
namespace Patch
open Mesh
variable {P : Patch} {m Q : ℕ} {a b r : ℝ} {s : Finset ℝ}

def MeshPoint (P : Patch) (m : ℕ) (t : ℝ) :=
  ∃ i j : ℤ, (m:ℝ)*P.X t = i ∧ (m:ℝ)*P.Y t = j

theorem spacing (p : P.Boxed) {x y : ℝ} (hx : x ∈ P.domain) (hy : y ∈ P.domain) (ne : x ≠ y)
    (mp : 0 < m) (gx : P.MeshPoint m x) (gy : P.MeshPoint m y) :
    1 ≤ |P.X x - P.X y| * (m:ℝ) := by
  obtain ⟨i,_,e,_⟩ := gx
  obtain ⟨j,_,f,_⟩ := gy
  have n : i ≠ j := by
    intro eq
    exact ne (p.1.strict.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      (mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0) (e.trans (eq ▸ f.symm))))
  rw [mul_comm,← abs_of_pos (Nat.cast_pos.mpr mp : (0:ℝ) < m),← abs_mul,mul_sub,e,f]
  have l : (1:ℤ) ≤ |i-j| := by rw [le_abs]; omega
  exact_mod_cast l

theorem short_patch (p : P.Boxed) (u : Set.Ioo a b ⊆ P.domain)
    (inc : PositiveMotion P.X P.DX a b) (l : a < b) (clean : P.Clean a b)
    (sub : ∀ x ∈ s, x ∈ Ioo a b)
    (mesh : ∀ t ∈ s, P.MeshPoint m t) (mp : 0 < m) (q : 0 < Q) (h : m ≤ Q^36)
    (pos : 0 < r) (large : 10 ≤ s.card)
    (nearby : ∀ t ∈ s, radius (P.X a) (P.X b) (P.X t) r)
    (dist : ∀ t ∈ s, ∀ z ∈ s, |P.X t-P.X z| ≤ r / widthFactor Q) :
    ∃ A : Bi, A ≠ 0 ∧ A.totalDegree ≤ 3 ∧ ∀ t ∈ s,
      MvPolynomial.eval (xy (P.X t) (P.Y t)) A = 0 := by
  let U := Set.Icc (P.X a+r) (P.X b-r)
  have mem (t : ℝ) (ht : t ∈ s) : P.X t ∈ U := by
    obtain ⟨z,w⟩ := nearby t ht
    constructor <;> linarith
  have inU (y : ℝ) (hy : y ∈ U) : y ∈ Set.Ioo (P.X a) (P.X b) :=
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have ii : Function.Injective (fun t : s => P.X t) := by
    intro x y e
    exact Subtype.ext (inc.strict.injOn (Ioo_subset_Icc_self (sub _ x.2))
      (Ioo_subset_Icc_self (sub _ y.2)) e)
  have nod (t : s) (j : Idx) : P.graph a b j 0 (P.X t) =
      P.X t ^ (powers j).1 * P.Y t ^ (powers j).2 := by
    rw [graph,Function.comp_apply,inc.left (Ioo_subset_Icc_self (sub _ t.2))]
    rfl
  have size (j : Idx) (k : ℕ) (hk : k ≤ 9) (y : ℝ) (hy : y ∈ U) :
      |P.graph a b j k y| ≤ (k.factorial:ℝ)*(4096/r)^k := by
    have rad : radius (P.X a) (P.X b) y r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (graph_bound p inc l u clean _ _ hk pos rad).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos k))
  obtain ⟨A,n,d,e⟩ := short_cubic (x := fun t : s => P.X t) (y := fun t => P.Y t)
    (by simpa using large) (U := U) ordConnected_Icc ii (fun t => mem _ t.2)
    (fun t z => dist _ t.2 _ z.2) mp (fun t => mesh _ t.2)
    (P.graph a b) nod (fun j k _ y hy => graph_der inc l u j k y (inU y hy)) size (short_scale h pos q)
  exact ⟨A,n,d,fun t ht => e ⟨t,ht⟩⟩

end Patch
end Orchard.ZeroCount
