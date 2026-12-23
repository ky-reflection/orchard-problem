import research.translation.PatchBound
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic
open ProjectiveCubic.PencilAxes
variable {K : Curve} {p : PencilAxes K} {B : Finset (Pt K)} {a b : ℝ}

def factor (p : PencilAxes K) : ℝ :=
  3*p.polynomial.lead*Homogeneous.det p.U p.V p.E

theorem normalize {d : ℝ} (p : PencilAxes K) (h : 0 < d) :
    ∃ k : ℝ, k*factor p > 0 ∧ (k = 1/d ∨ k = -(1/d)) := by
  have ne : factor p ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) p.polynomial.nonzero) p.base
  rcases ne.lt_or_gt with l|l
  · exact ⟨-(1/d),mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity)) l,Or.inr rfl⟩
  exact ⟨1/d,mul_pos (by positivity) l,Or.inl rfl⟩

theorem rate_pos {k t : ℝ} (h : 0 < p.profile.discr.eval t) (e : 0 < k*factor p) :
    0 < k*p.motion p.profile.lower t ∧ 0 < k*p.motion p.profile.upper t := by
  have v := (PencilProfile.visible_of_pos h).strict h
  have l := mul_pos_of_neg_of_neg (sub_neg.mpr v.xy) (sub_neg.mpr (v.xy.trans v.yz))
  have r := mul_pos (sub_pos.mpr (v.xy.trans v.yz)) (sub_pos.mpr v.yz)
  unfold motion speed
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_pos e (by linarith only [l,v.products.1]),div_pos e (by linarith only [r,v.products.2.2])⟩

theorem signed_grid {k d x : ℝ} {m : ℕ} {i : ℤ} (hm : 0 < m)
    (s : k = 1/d ∨ k = -(1/d)) (hi : |i| ≤ (m:ℤ)) (e : (m:ℝ)*(x/d) = i) :
    |k*x| ≤ 1 ∧ ∃ j : ℤ, (m:ℝ)*(k*x) = j := by
  have w : |(m:ℝ)*(x/d)| ≤ m := by rw [e];exact_mod_cast hi
  have v : |x/d| ≤ 1 := by
    rw [abs_mul,abs_of_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m)] at w
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (Nat.cast_pos.mpr hm)
  rcases s with rfl|rfl
  · rw [one_div,inv_mul_eq_div]
    exact ⟨v,i,e⟩
  rw [neg_mul,one_div,inv_mul_eq_div,abs_neg,mul_neg,e]
  exact ⟨v,-i,by simp⟩

theorem mesh_box {f g : ℝ → ℝ} (m : PositiveMotion f g a b) (_l : a < b)
    (u : f a = 0) (v : |f b| ≤ 1) : ∀ t ∈ Set.Icc a b, |f t| ≤ 1 := by
  intro t ht
  have j := m.strict.monotoneOn.mapsTo_Icc ht
  rw [abs_le] at v ⊢
  exact ⟨le_trans (by rw [u];norm_num) j.1,j.2.trans v.2⟩

theorem physical_bound :
    ∃ N : ℕ, ∀ {K : Curve} {p : PencilAxes K} {B : Finset (Pt K)} {a b : ℝ},
      p.Joined B a b → GridClosed B → ∀ Q : ℕ, 0 < Q → B.card+1 ≤ Q^36 →
      ∀ s : Finset ℝ, (∀ t ∈ s, t ∈ Ioo a b) → (∀ t ∈ s, p.Marked B t) →
      s.card ≤ N*Q^17 := by
  obtain ⟨N,H⟩ := Patch.count
  refine ⟨N,?_⟩
  intro K p B a b j cl Q pos h s loc marks
  obtain ⟨u,v,δ,hs,cu,cv,du,dv,grid⟩ := j.grid cl
  let L := (B.card+1:ℝ)*δ
  obtain ⟨k,kp,sk⟩ := normalize p (show 0 < L from mul_pos (by positivity) hs.1)
  have us (t) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun z => u z-u a) (p.motion p.profile.lower t) t :=
    (du t ht).sub_const _
  have vs (t) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun z => v z-v a) (p.motion p.profile.upper t) t :=
    (dv t ht).sub_const _
  let P : Patch := ⟨K,p,a,b,j.positive,fun z => u z-u a,fun z => v z-v a,us,vs,k,
    left_ne_zero_of_mul kp.ne',fun t e => (rate_pos (j.positive t e) kp).1⟩
  have mx : PositiveMotion P.X P.DX a b :=
    ⟨continuousOn_const.mul (cu.sub continuousOn_const),fun t ht => (us t ht).const_mul k,P.up⟩
  have my : PositiveMotion P.Y (fun t => k*p.motion p.profile.upper t) a b :=
    ⟨continuousOn_const.mul (cv.sub continuousOn_const),fun t ht => (vs t ht).const_mul k,
      fun t ht => (rate_pos (j.positive t ht) kp).2⟩
  have g (t) (ht : t ∈ Icc a b) (m : p.Marked B t) :
      |P.X t| ≤ 1 ∧ |P.Y t| ≤ 1 ∧ P.MeshPoint (B.card+1) t := by
    obtain ⟨i,z,hi,hz,e,f⟩ := grid t ht m
    have n : 0 < B.card+1 := Nat.succ_pos _
    obtain ⟨c,r,r₁⟩ := signed_grid (x := u t-u a) (i := i) n sk
      (by push_cast;exact hi) (by push_cast;exact e)
    obtain ⟨d,w,w₁⟩ := signed_grid (x := v t-v a) (i := z) n sk
      (by push_cast;exact hz) (by push_cast;exact f)
    exact ⟨c,d,r,w,r₁,w₁⟩
  have endp := g _ (right_mem_Icc.mpr j.lt.le) j.right
  have x := mesh_box mx j.lt (by simp [Patch.X,P]) endp.1
  have y := mesh_box my j.lt (by simp [Patch.Y,P]) endp.2.1
  exact H P B cl ⟨mx,fun t ht => ⟨x t (Ioo_subset_Icc_self ht),y t (Ioo_subset_Icc_self ht)⟩⟩
    x _ Q (Nat.succ_pos _) pos h s loc marks
    (fun t ht => (g t (Ioo_subset_Icc_self (loc t ht)) (marks t ht)).2.2)

end Orchard.ZeroCount
