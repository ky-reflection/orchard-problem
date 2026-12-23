import research.translation.PhysicalMesh
import research.translation.SparseIncidence
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes

theorem pencil_budget : ∃ C : ℕ, ∀ {K : Curve} (p : PencilAxes K)
    (B : Finset (Pt K)), GridClosed B → ∀ Q : ℕ, 0 < Q → B.card+1 ≤ Q^36 →
      (p.marks B).card ≤ C*Q^17 := by
  obtain ⟨N,h⟩ := physical_bound
  refine ⟨6+7*(N+2),?_⟩
  intro K p B cl Q qp mq
  have pos : 1 ≤ Q^17 := Nat.one_le_pow _ _ qp
  let D := p.profile.discr
  have n : D ≠ 0 := p.profile.discr_ne
  let cuts := D.roots.toFinset
  have co : cuts.card ≤ 6 := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans p.profile.discr_degree)
  apply le_trans (partition_bound (U := Set.univ) isOpen_univ ordConnected_univ
    (fun _ _ => trivial) cuts (N*Q^17+2) ?_)
  · calc
      _ ≤ 6*Q^17 + 7*(N*Q^17+2*Q^17) := Nat.add_le_add
        (co.trans (Nat.le_mul_of_pos_right _ pos)) (Nat.mul_le_mul (by omega)
          (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _))
      _ = _ := by ring
  intro a b _ clear s sub inside
  by_cases small : s.card ≤ 1
  · omega
  have big : 1 < s.card := by omega
  have marks (t) (ht : t ∈ s) : p.Marked B t := (mem_filter.mp (sub ht)).2
  have m := Finset.card_pos.mp (show 0 < s.card by omega)
  let l := s.min' m
  let r := s.max' m
  have L : l ∈ s := s.min'_mem _
  have R : r ∈ s := s.max'_mem _
  have lt : l < r := by
    obtain ⟨x,hx,y,hy,d⟩ := Finset.one_lt_card.mp big
    rcases d.lt_or_gt with d|d
    · exact (s.min'_le x hx).trans_lt (d.trans_le (s.le_max' y hy))
    exact (s.min'_le y hy).trans_lt (d.trans_le (s.le_max' x hx))
  have reg (t) (ht : t ∈ Ioo l r) : 0 < D.eval t := by
    by_contra! bad
    have v := Icc_subset_Ioo (inside _ L).1 (inside _ R).2
    obtain ⟨w,hw,e⟩ := isPreconnected_Ioo.intermediate_value
      (v (Ioo_subset_Icc_self ht)) (inside l L)
      D.differentiable.continuous.continuousOn ⟨bad,(marks l L).visible.2⟩
    exact clear _ hw (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots n).mpr e))
  have j : p.Joined B l r := ⟨lt,marks _ L,marks _ R,reg⟩
  let T := (s.erase l).erase r
  have k : T.card ≤ N*Q^17 := by
    apply h j cl Q qp mq
    · intro t ht
      obtain ⟨nr,e⟩ := Finset.mem_erase.mp ht
      obtain ⟨nl,f⟩ := Finset.mem_erase.mp e
      exact ⟨(s.min'_le t f).lt_of_ne nl.symm,(s.le_max' t f).lt_of_ne nr⟩
    exact fun t ht => marks t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
  have z := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨lt.ne',R⟩)
  have := Finset.card_erase_add_one L
  unfold T at k
  omega

theorem grid_budget : ∃ C : ℕ, ∀ {K : Curve} (B : Finset (Pt K)),
    GridClosed B → ∀ E : Point, ∀ Q : ℕ, 0 < Q → B.card+1 ≤ Q^36 →
      (gridMarks B E).card ≤ C*Q^17 := by
  obtain ⟨C,h⟩ := pencil_budget
  refine ⟨C,?_⟩
  intro K B cl E Q q m
  unfold gridMarks
  split
  · simp
  rename_i off
  obtain ⟨p,hp,clear,_⟩ := (PencilAxes.affine K E off).choose_chart cl
  exact (PencilAxes.marks_cover clear hp).trans (h p B cl Q q m)

theorem choose_scale (M : ℕ) (hm : 0 < M) :
    ∃ Q : ℕ, 0 < Q ∧ M+1 ≤ Q^36 ∧ Q^36 ≤ 2^36*M := by
  have h : ∃ n : ℕ, M+1 ≤ n^36 := ⟨M+1,by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ 36 by decide)⟩
  let Q := Nat.find h
  have e : M+1 ≤ Q^36 := Nat.find_spec h
  have p : 0 < Q := Nat.pos_of_ne_zero (by intro z; simp [z] at e)
  have b : (Q-1)^36 ≤ M := Nat.lt_succ_iff.mp
    (lt_of_not_ge (Nat.find_min h (show Q-1 < Q by omega)))
  refine ⟨Q,p,e,?_⟩
  by_cases t : Q = 1
  · simp [t] at e; omega
  calc
    _ ≤ (2*(Q-1))^36 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ b

theorem grid_power : ∃ C : ℕ, ∀ {K : Curve} (B : Finset (Pt K)),
    GridClosed B → B.Nonempty → ∀ E : Point, (gridMarks B E).card^36 ≤ C * B.card^17 := by
  obtain ⟨D,h⟩ := grid_budget
  refine ⟨D^36*(2^36)^17,?_⟩
  intro K B cl b E
  obtain ⟨Q,p,m,u⟩ := choose_scale _ (Finset.card_pos.mpr b)
  apply (Nat.pow_le_pow_left (h B cl E Q p m) 36).trans
  rw [mul_pow,← pow_mul,mul_comm 17, pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)

#print axioms grid_power

end Orchard.ZeroCount
