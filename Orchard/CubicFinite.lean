import Orchard.CubicGrid
import Orchard.Polar

/-!
# Finite fibres and infinitely many smooth real points

The line at infinity contains at most three smooth points. Every
full real cubic with no line component has infinitely many smooth
affine points. For a fixed smooth projective completion even the
points at infinity give nonzero polar conics. This bounds the number
of affine tangencies with that completion.
-/

noncomputable section
open scoped Classical

namespace Orchard.ProjectiveCubic

open Homogeneous (det lift)
open OrchardPlane (Form many_ordered)
open RealRows (Quad)

variable {C : Curve} {p q : Pt C} {F : Form ℝ} {P : Homogeneous}

theorem at_infinity (h : p.rep.z ≠ 1) : p.rep.z = 0 :=
  (p.normal.resolve_left h).1

theorem finite_infinity (C : Curve) : Set.Finite {p : Pt C | p.rep.z ≠ 1} := by
  let I := {p : Pt C | p.rep.z ≠ 1}
  by_cases h : I.Subsingleton
  · exact h.finite
  obtain ⟨p,hp,q,hq,hne⟩ := Set.not_subsingleton_iff.mp h
  apply (((Set.finite_singleton (star p q)).insert q).insert p).subset
  intro r hr
  by_cases hpr : p = r
  · exact Or.inl hpr.symm
  by_cases hqr : q = r
  · exact Or.inr (Or.inl hqr.symm)
  have he := (star_collinear hne hpr hqr).mpr
    (by simp [det,at_infinity hp,at_infinity hq,at_infinity hr])
  simp [he]

theorem affineCoords_inj {A : Set (Pt C)} (h : ∀ p ∈ A, p.rep.z = 1) :
    Set.InjOn affineCoords A := by
  intro p hp q hq he
  apply Pt.ext
  rw [← lift_affineCoords (h p hp), ← lift_affineCoords (h q hq), he]

theorem extra_smooth (C : Curve) (S : Finset Point) :
    ∃ x ∉ S, C.F.value x.1 x.2 = 0 ∧ C.F.smooth x := by
  obtain ⟨x,hx,hzx⟩ := RealRows.extra_zero C.full S
  by_cases hs : C.F.smooth x
  · exact ⟨x,hx,hzx,hs⟩
  obtain ⟨y,hy,hzy⟩ := RealRows.extra_zero C.full (insert x S)
  refine ⟨y,fun hm => hy (Finset.mem_insert_of_mem hm),hzy,?_⟩
  by_contra hn
  exact hy (Finset.mem_insert.mpr (Or.inl (RealRows.singular_unique C.noLine hzy hn hzx hs)))

theorem infinite_points (C : Curve) : Infinite (Pt C) := by
  constructor
  intro h
  let _ : Finite (Pt C) := h
  have hfinite := Set.finite_range (affineCoords (C := C))
  obtain ⟨x,hx,hz,hs⟩ := extra_smooth C hfinite.toFinset
  exact hx (hfinite.mem_toFinset.mpr ⟨affinePoint C x hz hs,rfl⟩)

/-- Homogeneous polar evaluated in the affine chart. The last coordinate
    of the fixed projective point can be zero. -/
def projectivePolar (F : Form ℝ) (P : Homogeneous) : Quad :=
  ⟨P.z*F.c20 + 3*P.x*F.c30 + P.y*F.c21,
   P.z*F.c11 + 2*P.x*F.c21 + 2*P.y*F.c12,
   P.z*F.c02 + P.x*F.c12 + 3*P.y*F.c03,
   2*P.z*F.c10 + 2*P.x*F.c20 + P.y*F.c11,
   2*P.z*F.c01 + P.x*F.c11 + 2*P.y*F.c02,
   3*P.z*F.c00 + P.x*F.c10 + P.y*F.c01⟩

theorem projectivePolar_value (F : Form ℝ) (P : Homogeneous) (p : Point) :
    (projectivePolar F P).value p.1 p.2 = D F (lift p) P := by
  dsimp only [Quad.value,projectivePolar,D,dot,gradient,lift]
  ring1

private theorem D_poly (F : Form ℝ) (P : Homogeneous) (x y : ℝ) :
    OrchardPlane.Poly (fun z => D F ⟨x,y,z⟩ P) := by
  let Q := projectivePolar F P
  rw [show (fun z => D F ⟨x,y,z⟩ P) = fun z =>
    (Q.c00*z+(Q.c10*x+Q.c01*y))*z+(Q.c20*x^2+Q.c11*x*y+Q.c02*y^2) by
      funext z; dsimp only [D,dot,gradient,Q,projectivePolar]; ring1]
  exact (OrchardPlane.quadratic_poly _ _ _).poly

theorem projectivePolar_nonzero (hs : Smooth F P) :
    ∃ x y, (projectivePolar F P).value x y ≠ 0 := by
  by_contra hn
  have hz (Q : Homogeneous) : D F Q P = 0 := by
    obtain ⟨x,y,z⟩ := Q
    apply OrchardPlane.unique_off many_ordered (D_poly F P x y) 0 _ z
    intro t ht
    have he : (⟨x,y,t⟩ : Homogeneous) = (lift (x/t,y/t)).scale t := by
      simp [lift, Homogeneous.scale, mul_div_cancel₀ _ ht]
    have hq : (projectivePolar F P).value (x/t) (y/t) = 0 :=
      by_contra fun h => hn ⟨x/t,y/t,h⟩
    rw [he,D_scale,← projectivePolar_value,hq,mul_zero]
  obtain ⟨Q,hQ⟩ := hs
  apply hQ
  have h₁ := hz (comb P Q 1 1)
  have h₂ := hz (comb P Q 1 (-1))
  rw [D_comb_left] at h₁ h₂
  linear_combination h₁ / 4 - h₂ / 4

theorem doubles_affine_le_six (q : Pt C) (A : Finset (Pt C))
    (ha : ∀ p ∈ A, p.rep.z = 1) (hd : ∀ p ∈ A, star p p = q) : A.card ≤ 6 := by
  have hi : Set.InjOn (affineCoords (C := C)) (A : Set (Pt C)) :=
    affineCoords_inj (fun p hp => ha p hp)
  rw [← Finset.card_image_of_injOn (s := A) (f := affineCoords) hi]
  apply Quad.six C.full C.noLine (projectivePolar_nonzero q.smooth)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [← value_lift C.F (affineCoords p),projectivePolar_value,lift_affineCoords (ha p hp)]
  exact ⟨p.zero,(star_eq_iff.mp (hd p hp)).first rfl⟩

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.finite_infinity
#print axioms Orchard.ProjectiveCubic.extra_smooth
#print axioms Orchard.ProjectiveCubic.infinite_points
#print axioms Orchard.ProjectiveCubic.projectivePolar_nonzero
#print axioms Orchard.ProjectiveCubic.doubles_affine_le_six
