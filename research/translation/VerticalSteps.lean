import research.translation.VectorGap

/-! Each vertex has a single step in one common affine chart. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Homogeneous (lift)

def shifted (p q r : Point) (b c : ℝ) :=
  ∃ d e : ℝ, |d| = b ∧ |e| = c ∧
    Collinear p (q.1,q.2+d) (r.1,r.2+e)

def Vertical (S : Finset Point) (T : Triples) :=
  ∃ (g : Point → Point) (s : Point → ℝ), Set.InjOn g ↑S ∧ (∀ p ∈ S, 0 < s p) ∧
    ∀ p q r, T p q r → (g p).1 ≠ (g q).1 ∧ Collinear (g p) (g q) (g r) ∧
      shifted (g p) (g q) (g r) (s q) (s r)

private theorem balance {p q r : Point} {b c : ℝ} (h : Collinear p q r)
    (hs : shifted p q r b c) : |q.1-p.1| * c = |r.1-p.1| * b := by
  obtain ⟨d,e,rfl,rfl,h'⟩ := hs
  have he : (q.1-p.1)*e = (r.1-p.1)*d := by
    simp only [Collinear] at h h'
    linarith
  rw [← abs_mul,← abs_mul,he]

private theorem signRule {a b c x y z : ℝ} (ha : a ≠ 0) (hb : |a| = |b|)
    (hc : |a| = |c|) (h : a*x + b*y + c*z = 0) : signed x y z := by
  rcases abs_eq_abs.mp hb with h1|h1 <;> rcases abs_eq_abs.mp hc with h2|h2
  · left
    apply (mul_eq_zero.mp (show a*(x+y+z) = 0 by rw [← h1,← h2] at h; linarith)).resolve_left ha
  · right; left
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show a*(x+y-z) = 0 by rw [← h1] at h; rw [h2] at h ⊢; linarith)).resolve_left ha
  · right; right; left
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show a*(x+z-y) = 0 by rw [← h2] at h; rw [h1] at h ⊢; linarith)).resolve_left ha
  · right; right; right
    apply sub_eq_zero.mp
    have hb' : b = -a := by linarith
    have hc' : c = -a := by linarith
    rw [hb',hc'] at h
    exact (mul_eq_zero.mp (show a*(y+z-x) = 0 by linarith)).resolve_left ha

theorem vertical_vectors {S : Finset Point} {T : Triples}
    (ht : linearTriple S T) (hw : Vertical S T) : Vectors S T := by
  obtain ⟨g,s,hi,hp,hcol⟩ := hw
  let f := fun p => (lift (g p)).scale (s p)⁻¹
  have nz (p) (h : p ∈ S) : s p ≠ 0 := (hp p h).ne'
  refine ⟨f,fun p h => Or.inr (Or.inr (by simp [f,Homogeneous.scale,lift,nz p h])),?_,?_⟩
  · rintro p h q k ne ⟨t,_,e⟩
    have hz := congrArg Homogeneous.z e
    have hx := congrArg Homogeneous.x e
    have hy := congrArg Homogeneous.y e
    simp only [f,Homogeneous.scale,lift,mul_one] at hx hy hz
    rw [← mul_assoc,← hz] at hx hy
    exact ne (hi h k (Prod.ext (mul_left_cancel₀ (inv_ne_zero (nz p h)) hx)
      (mul_left_cancel₀ (inv_ne_zero (nz p h)) hy)))
  intro p q r h u v
  obtain ⟨hr,h1,h2⟩ := ht h
  obtain ⟨_,hc,hs⟩ := hcol p q r h
  obtain ⟨_,hc',hs'⟩ := hcol q p r h1
  obtain ⟨hne,_,_⟩ := hcol q r p (ht h1).2.2
  have e := balance hc hs
  have e' := balance hc' hs'
  apply signRule (a := ((g q).1-(g r).1)*s p) (b := ((g r).1-(g p).1)*s q)
    (c := ((g p).1-(g q).1)*s r)
  · exact mul_ne_zero (sub_ne_zero.mpr hne) (nz _ hr.p_mem)
  · rw [abs_mul,abs_mul,abs_of_pos (hp _ hr.p_mem),abs_of_pos (hp _ hr.q_mem),
        abs_sub_comm (g q).1 (g r).1,← e',← e,abs_sub_comm]
  · rw [abs_mul,abs_mul,abs_of_pos (hp _ hr.p_mem),abs_of_pos (hp _ hr.r_mem),
        abs_sub_comm (g q).1 (g r).1,← e']
  · simp only [f,Homogeneous.den_scale, mul_assoc, mul_inv_cancel_left₀ (nz p hr.p_mem),
      mul_inv_cancel_left₀ (nz q hr.q_mem), mul_inv_cancel_left₀ (nz r hr.r_mem)]
    simp only [Homogeneous.den,lift]
    unfold Collinear at hc
    linarith only [congrArg (fun t : ℝ => v*t) hc]

#print axioms vertical_vectors
end Orchard.RealRows.TheoremC
