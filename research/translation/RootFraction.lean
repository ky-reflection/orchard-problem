import research.translation.RootCalculus
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
namespace Family
variable {ι : Type} {W : Family ι} {f g : Fn ι}

open MvPolynomial

set_option maxHeartbeats 250000 in
theorem cont_read (W : Family ι) (i) (q : Expr (Co ι)) :
    ContinuousOn (fun t => W.read i t q) (W.dom i) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [read,eval₂Hom_C]
    have e (t : ℝ) : spec i t a = (a.map (Pi.evalRingHom _ i)).eval t := rfl
    simp_rw [e]
    have aux (q : Polynomial ℝ) : ContinuousOn (fun t => q.eval t) (W.dom i) :=
      q.differentiable.continuous.continuousOn
    exact aux _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [read,eval₂Hom_X']
    exact (W.roots_simple j i).1

theorem Rat.fraction (h : W.Rat f) :
    ∃ a b : Expr (Co ι), ∀ i t, t ∈ W.dom i →
      W.read i t b ≠ 0 ∧ f i t = W.read i t a / W.read i t b := by
  induction h with
  | const a =>
    refine ⟨C (Polynomial.C a),1,?_⟩
    intro i t _
    rw [map_one,div_one,read,eval₂Hom_C]
    simp [spec,K]
  | poly a n h =>
    refine ⟨C (encode a n),1,?_⟩
    intro i t _
    rw [map_one,div_one,read,eval₂Hom_C,encoded a n h]
    exact ⟨one_ne_zero,rfl⟩
  | root j =>
    refine ⟨X j,1,?_⟩
    intro i t _
    rw [map_one,div_one,read,eval₂Hom_X']
    exact ⟨one_ne_zero,rfl⟩
  | add _ _ h k =>
    obtain ⟨a,b,u⟩ := h
    obtain ⟨c,d,v⟩ := k
    refine ⟨a*d+c*b,b*d,fun i t ht => ?_⟩
    obtain ⟨m,x⟩ := u i t ht
    obtain ⟨n,y⟩ := v i t ht
    simp only [map_add,map_mul,Pi.add_apply,x,y]
    exact ⟨mul_ne_zero m n,by field_simp⟩
  | sub _ _ h k =>
    obtain ⟨a,b,u⟩ := h
    obtain ⟨c,d,v⟩ := k
    refine ⟨a*d-c*b,b*d,fun i t ht => ?_⟩
    obtain ⟨m,x⟩ := u i t ht
    obtain ⟨n,y⟩ := v i t ht
    simp only [map_sub,map_mul,Pi.sub_apply,x,y]
    exact ⟨mul_ne_zero m n,by field_simp⟩
  | mul _ _ h k =>
    obtain ⟨a,b,u⟩ := h
    obtain ⟨c,d,v⟩ := k
    refine ⟨a*c,b*d,fun i t ht => ?_⟩
    obtain ⟨m,x⟩ := u i t ht
    obtain ⟨n,y⟩ := v i t ht
    simp only [map_mul,Pi.mul_apply,x,y]
    exact ⟨mul_ne_zero m n,div_mul_div_comm ..⟩
  | div _ _ nz h k =>
    obtain ⟨a,b,u⟩ := h
    obtain ⟨c,d,v⟩ := k
    refine ⟨a*d,b*c,fun i t ht => ?_⟩
    obtain ⟨m,x⟩ := u i t ht
    obtain ⟨_,y⟩ := v i t ht
    have n := nz _ _ ht
    rw [y] at n
    simp only [map_mul,Pi.div_apply,x,y]
    exact ⟨mul_ne_zero m (fun z => n (by rw [z,zero_div])),by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring⟩

theorem Rat.split (h : W.Rat f) : W.Split f := by
  obtain ⟨a,b,m⟩ := h.fraction
  obtain ⟨N,n⟩ := W.split_value a (fun i => W.cont_read i a)
  refine ⟨N,fun i => ?_⟩
  obtain ⟨s,k,c⟩ := n i
  refine ⟨s,k,fun l r sub clear => ?_⟩
  have e (t) (ht : t ∈ Ioo l r) : f i t = 0 ↔ W.read i t a = 0 := by
    obtain ⟨x,y⟩ := m i t (sub ht)
    rw [y,div_eq_zero_iff]; simp [x]
  exact (c l r sub clear).imp (fun u t ht => (e t ht).mpr (u t ht))
    (fun u t ht => mt (e t ht).mp (u t ht))

end Family
end Orchard.ZeroCount
