import research.translation.PCrossing
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q R : Homogeneous}

theorem jd (P Q R : Homogeneous) : dot (joinRow P Q) R = det P Q R := by
  unfold dot joinRow det
  dsimp
  ring

theorem dl (p q r : Point) : det (lift p) (lift q) (lift r) = 0 ↔ r ∈ line p q := by
  rw [Homogeneous.det_lift,sub_eq_zero]
  rfl

theorem ds (P Q : Homogeneous) (s : ℝ) : dot (P.scale s) Q = s * dot P Q := by
  simp only [dot,Homogeneous.scale]; ring

theorem dc (P Q R : Homogeneous) (a b : ℝ) :
    dot P (comb Q R a b) = a * dot P Q + b * dot P R := by
  simp only [dot,comb]; ring

theorem dt (P Q : Homogeneous) : dot P Q = dot Q P := by unfold dot; ring

theorem jv (h : Independent P Q) : (joinRow P Q).Valid := by
  obtain ⟨T,ht⟩ := h
  rw [← jd] at ht
  unfold Homogeneous.Valid
  by_contra! he
  exact ht (by simp [dot,he.1,he.2.1,he.2.2])

theorem vanishes (h : Independent P Q) (a : dot O P = 0) (b : dot O Q = 0)
    (e : det P Q R = 0) : dot O R = 0 := by
  obtain ⟨u,v,rfl⟩ := h.span e
  rw [dc,a,b]; ring

theorem third (_h : Independent P Q) (v : O.Valid) (a : dot O P = 0) (b : dot O Q = 0)
    (e : dot O R = 0) : det P Q R = 0 := by
  have f (T) := ProjectiveCubic.dot_det O P Q R T
  simp only [a,b,e,mul_zero,add_zero] at f
  have aux (T) (hn : dot O T ≠ 0) := (mul_eq_zero.mp (f T)).resolve_right hn
  rcases v with u|u|u
  · exact aux ⟨1,0,0⟩ (by simpa [dot] using u)
  · exact aux ⟨0,1,0⟩ (by simpa [dot] using u)
  · exact aux ⟨0,0,1⟩ (by simpa [dot] using u)

theorem row_exists (h : IsLine A) :
    ∃ L : Homogeneous, L.Valid ∧ ∀ x, dot L (lift x) = 0 ↔ x ∈ A := by
  obtain ⟨p,q,n,rfl⟩ := h
  have hne : lift p ≠ lift q := fun e => n (Prod.ext (congrArg Homogeneous.x e)
    (congrArg Homogeneous.y e))
  exact ⟨_,jv (ProjectiveCubic.independent_of_ne (ProjectiveCubic.normal_lift _)
    (ProjectiveCubic.normal_lift _) hne),fun x => by rw [jd,dl]⟩

def row (A : Set Point) := if h : IsLine A then (row_exists h).choose else ⟨0,0,0⟩
theorem rv (h : IsLine A) : (row A).Valid := by
  rw [row,dite_eq_left h]; exact (row_exists h).choose_spec.1
theorem rm (h : IsLine A) {p} : dot (row A) (lift p) = 0 ↔ p ∈ A := by
  rw [row,dite_eq_left h]; exact (row_exists h).choose_spec.2 _

theorem ind (a : IsLine A) (b : IsLine B) (n : A ≠ B) : Independent (row A) (row B) := by
  by_contra e
  obtain ⟨c,hc⟩ := ProjectiveCubic.scaled_of_dependent (rv a) e
  have nc : c ≠ 0 := by
    intro eq
    have u := rv b
    simp [hc,eq,Homogeneous.Valid,Homogeneous.scale] at u
  apply n
  ext x
  rw [← rm a,← rm b,hc,ds,mul_eq_zero,or_iff_right nc]

def On (O : Homogeneous) (A : Set Point) := dot (row A) O = 0
theorem meet (a : IsLine A) (b : IsLine B) (n : A ≠ B) :
    ∃ O, Normal O ∧ On O A ∧ On O B := by
  obtain ⟨c,_,h⟩ := ProjectiveCubic.exists_normal (jv (ind a b n))
  refine ⟨_,h,?_,?_⟩ <;> unfold On <;> rw [dt,ds,jd] <;> simp

theorem single (a : IsLine A) (b : IsLine B) (n : A ≠ B)
    (o : Normal O) (p : Normal P) (u : On O A) (v : On O B) (w : On P A) (x : On P B) :
    O = P := by
  by_contra e
  have h := ProjectiveCubic.independent_of_ne o p e
  obtain ⟨T,ht⟩ := h
  have d := ind a b n
  obtain ⟨R,hr⟩ := ind a b n
  have e1 : dot O (row A) = 0 := (dt _ _).trans u
  have e2 : dot O (row B) = 0 := (dt _ _).trans v
  have f1 : dot P (row A) = 0 := (dt _ _).trans w
  have f2 : dot P (row B) = 0 := (dt _ _).trans x
  have k : ∀ X, det (row A) (row B) X * dot O R = det (row A) (row B) R * dot O X := by
    intro X
    simpa only [e1,e2,mul_zero,zero_add] using ProjectiveCubic.dot_det O (row A) (row B) X R
  have l : ∀ X, det (row A) (row B) X * dot P R = det (row A) (row B) R * dot P X := by
    intro X
    simpa only [f1,f2,mul_zero,zero_add] using ProjectiveCubic.dot_det P (row A) (row B) X R
  have nr : dot O R ≠ 0 := fun eq => hr (third d o.valid e1 e2 eq)
  have eq (X) : dot O X * dot P R = dot P X * dot O R := by
    apply mul_left_cancel₀ hr
    linear_combination dot O R * l X - dot P R * k X
  apply ht
  apply mul_right_cancel₀ nr
  have hx := eq ⟨1,0,0⟩
  have hy := eq ⟨0,1,0⟩
  have hz := eq ⟨0,0,1⟩
  simp [dot] at hx hy hz
  unfold det dot
  linear_combination (O.y*T.z-O.z*T.y)*hx + (O.z*T.x-O.x*T.z)*hy + (O.x*T.y-O.y*T.x)*hz

theorem on_iff (a : IsLine A) (u : p ∈ A) (v : q ∈ A) (n : p ≠ q) :
    On O A ↔ det (lift p) (lift q) O = 0 := by
  have h := ProjectiveCubic.independent_of_ne (ProjectiveCubic.normal_lift p)
    (ProjectiveCubic.normal_lift q) (fun e => n (Prod.ext (congrArg Homogeneous.x e)
      (congrArg Homogeneous.y e)))
  exact ⟨third h (rv a) ((rm a).mpr u) ((rm a).mpr v),
    vanishes h ((rm a).mpr u) ((rm a).mpr v)⟩

theorem through (a : IsLine A) (o : Normal O) (u : On O A) (v : p ∈ A)
    (ne : O ≠ lift p) : det O (lift p) (lift q) = 0 ↔ q ∈ A := by
  have i := ProjectiveCubic.independent_of_ne o (ProjectiveCubic.normal_lift p) ne
  rw [← rm a]
  exact ⟨vanishes i u ((rm a).mpr v), third i (rv a) u ((rm a).mpr v)⟩

end Orchard.RealRows.TheoremC.Pencil
