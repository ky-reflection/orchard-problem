import research.translation.OrbitFamily
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

def Clear (J : Set ℝ) (s : Finset ℝ) := ∀ x ∈ J, x ∉ s

def Stable (J : Set ℝ) (f : ℝ → ℝ) :=
  (∀ t ∈ J, f t = 0) ∨ (∀ t ∈ J, f t ≠ 0)

def Cuts (U : Set ℝ) (f : ℝ → ℝ) (s : Finset ℝ) :=
  ∀ a b : ℝ, Ioo a b ⊆ U → Clear (Ioo a b) s → Stable (Ioo a b) f

theorem split_zero {J : Set ℝ} (conn : IsPreconnected J) {f g : ℝ → ℝ}
    (c : ContinuousOn f J) (d : ContinuousOn g J)
    (cover : ∀ x ∈ J, f x ≠ 0 → g x = 0)
    (sep : ∀ x ∈ J, f x = 0 → g x ≠ 0) : Stable J f := by
  by_cases h : ∀ x ∈ J, f x ≠ 0
  · exact .inr h
  push Not at h
  obtain ⟨x,hx,m⟩ := h
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  have cl : IsClopen {z : J | f z = 0} := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.mp c) continuous_const,?_⟩
    have e : {z : J | f z = 0} = {z : J | g z = 0}ᶜ :=
      Set.ext fun z => ⟨sep _ z.2,fun u => by_contra (fun v => u (cover _ z.2 v))⟩
    rw [e]
    exact (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp d) continuous_const).isOpen_compl
  have a := cl.eq_univ ⟨⟨x,hx⟩,m⟩
  exact .inl fun y hy => show (⟨y,hy⟩ : J) ∈ {z : J | f z = 0} by rw [a]; trivial

open Polynomial

theorem least_cut {U : Set ℝ} {f : ℝ → ℝ} (c : ContinuousOn f U)
    (q : ℕ → ℝ[X]) (m : q 6 = 1)
    (e : ∀ t ∈ U, ∑ j ∈ Finset.range 7, (q j).eval t * (f t)^j = 0) :
    ∃ j ≤ 6, Cuts U f (q j).roots.toFinset := by
  have ex : ∃ j, q j ≠ 0 := ⟨6,by rw [m]; simp⟩
  let j := Nat.find ex
  have ne : q j ≠ 0 := Nat.find_spec ex
  have l : j ≤ 6 := Nat.find_min' ex (by rw [m]; simp)
  refine ⟨j,l,?_⟩
  intro a b sub clear
  let g := fun t : ℝ => ∑ k ∈ Finset.range 7, (q k).eval t * f t ^ (k-j)
  have d : ContinuousOn g (Ioo a b) := by
    have cf := c.mono sub
    unfold g
    have hq (i : ℕ) : ContinuousOn (fun u => (q i).eval u) (Ioo a b) := (q i).differentiable.continuous.continuousOn
    fun_prop
  refine split_zero isPreconnected_Ioo (c.mono sub) d ?_ ?_
  · intro t ht n
    apply mul_left_cancel₀ (pow_ne_zero j n)
    rw [mul_zero,← e t (sub ht)]
    unfold g
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rcases lt_or_ge k j with h|h
    · have u : q k = 0 := not_not.mp (Nat.find_min ex h)
      simp [u]
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le h]
  intro t ht z
  have u : g t = (q j).eval t := by
    unfold g
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ n
      rcases lt_or_gt_of_ne n with h|h
      · have v : q k = 0 := not_not.mp (Nat.find_min ex h)
        simp [v]
      rw [z,zero_pow (by omega : k-j ≠ 0),mul_zero]
    exact fun k => (k (mem_range.mpr (by omega))).elim
  rw [u]
  exact fun z => clear t ht (Multiset.mem_toFinset.mpr ((mem_roots ne).mpr z))
namespace Family
variable {ι : Type} {W : Family ι} {f g : Fn ι}

def Split (W : Family ι) (f : Fn ι) :=
  ∃ N : ℕ, ∀ i, ∃ s : Finset ℝ, s.card ≤ N ∧ Cuts (W.dom i) (f i) s

theorem split_value (W : Family ι) (q : Expr (Co ι))
    (c : ∀ i, ContinuousOn (fun t => W.read i t q) (W.dom i)) :
    W.Split (fun i t => W.read i t q) := by
  obtain ⟨a,one,h⟩ := W.characteristic q
  refine ⟨(Finset.range 7).sup (fun j => (a j).natDegree),?_⟩
  intro i
  let b (j) := (a j).map (Pi.evalRingHom _ i)
  obtain ⟨j,l,k⟩ := least_cut (c i) b (by simp [b,one]) (h i)
  refine ⟨_,?_,k⟩
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (Finset.le_sup (f := fun j => (a j).natDegree)
      (Finset.mem_range.mpr (by omega)))))

end Family
end Orchard.ZeroCount
