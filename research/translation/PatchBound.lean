import research.translation.GraphCubic
import research.translation.FiniteScales
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes
namespace Patch
open Mesh
variable {P : Patch} {m Q : ℕ} {a b r : ℝ} {s : Finset ℝ}

theorem count : ∃ N : ℕ, ∀ (P : Patch) (B : Finset (Pt P.curve)), GridClosed B →
    P.Boxed → (∀ t ∈ Icc P.a P.b, |P.X t| ≤ 1) →
    ∀ m Q : ℕ, 0 < m → 0 < Q → m ≤ Q^36 →
    ∀ s : Finset ℝ, (∀ t ∈ s, t ∈ P.domain) → (∀ t ∈ s, P.p.Marked B t) →
      (∀ t ∈ s, P.MeshPoint m t) → s.card ≤ N*Q^17 := by
  obtain ⟨n,H⟩ := marked_bound
  obtain ⟨C,J⟩ := jet_cuts
  let K := 2*37*(2*(4096*(Nat.factorial 10+1))+1)
  let N := max 10 n
  refine ⟨C+(C+1)*(N*K),?_⟩
  intro P B cl box unit m Q mp qp mq s sub marks mesh
  obtain ⟨cuts,num,clean⟩ := J P
  apply le_trans (partition_bound isOpen_Ioo ordConnected_Ioo sub cuts (N*boxes Q) ?_)
  · have z : 1 ≤ Q^17 := Nat.one_le_pow _ _ qp
    have e : boxes Q ≤ K*Q^17 := boxes_bound qp
    calc
      _ ≤ C*Q^17 + (C+1)*(N*(K*Q^17)) :=
        Nat.add_le_add (num.trans (Nat.le_mul_of_pos_right C z))
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ e))
      _ = _ := by ring
  intro a b u c F f loc
  rcases F.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨t,ht⟩ := ne
  have lt := (loc _ ht).1.trans (loc _ ht).2
  have cc : Set.Icc a b ⊆ Set.Icc P.a P.b := by
    have e := closure_mono u
    rw [closure_Ioo lt.ne,closure_Ioo
      ((sub _ (f ht)).1.trans (sub _ (f ht)).2).ne] at e
    exact e
  have M := local_motion box cc u
  have near' (t) (ht : t ∈ F) : 0 ≤ near (P.X a) (P.X b) (P.X t) ∧
      near (P.X a) (P.X b) (P.X t) ≤ 1 := by
    obtain ⟨l,r⟩ := M.strict.mapsTo_Ioo (loc _ ht)
    have a₀ := (abs_le.mp (unit a (cc (left_mem_Icc.mpr lt.le)))).1
    have b₀ := (abs_le.mp (unit b (cc (right_mem_Icc.mpr lt.le)))).2
    unfold near
    rw [le_min_iff,min_le_iff]
    exact ⟨⟨by linarith,by linarith⟩,by by_contra! bad;linarith⟩
  have Nbig : 10 ≤ N := le_max_left _ _
  apply scale_cover mp qp mq _ _ near'
    (fun x hx y hy h => spacing box (sub _ (f hx)) (sub _ (f hy)) h mp
      (mesh _ (f hx)) (mesh _ (f hy))) _ (by omega)
  intro r pos T m rad dist
  by_cases small : T.card < 10
  · omega
  have subT := m.trans f
  obtain ⟨A,nA,deg,eq⟩ := short_patch box u M lt (clean a b u c)
    (fun t ht => loc t (m ht)) (fun t ht => mesh t (subT ht)) mp qp mq pos
    (le_of_not_gt small) rad dist
  exact (H P B cl A deg nA T (fun t h => sub t (subT h)) (fun t h => marks t (subT h)) eq).trans
    (le_max_right _ _)

end Patch

end Orchard.ZeroCount
