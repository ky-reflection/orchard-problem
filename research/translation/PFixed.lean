import research.translation.PMarks
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

theorem lifts (n : p ≠ q) : Independent (lift p) (lift q) :=
  ProjectiveCubic.independent_of_ne (ProjectiveCubic.normal_lift _)
    (ProjectiveCubic.normal_lift _) (fun e => n (Prod.ext (congrArg Homogeneous.x e)
      (congrArg Homogeneous.y e)))

theorem coords (a : IsLine A) (u : p ∈ A) (v : q ∈ A) (n : p ≠ q) (w : r ∈ A)
    (s : p ≠ r) (t : q ≠ r) :
    ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ lift r = comb (lift p) (lift q) i j := by
  obtain ⟨i,j,e⟩ := (lifts n).span ((on_iff a u v n).mp ((rm a).mpr w))
  refine ⟨i,j,?_,?_,e⟩
  · intro h
    exact (lifts t).ne_scaled j (by rw [e,h]; simp [comb, Homogeneous.scale])
  · intro h
    exact (lifts s).ne_scaled i (by rw [e,h]; simp [comb, Homogeneous.scale])

/-- Pull back the equation of the second ray through the intersection
of the first ray with the target line. -/
def rel (p u : Point) (C : Set Point) (s t : Homogeneous) :=
  dot (row C) (lift p) * det (lift u) t s - dot (row C) s * det (lift u) t (lift p)

theorem step_rel {u b : Point} (hc : IsLine C) (hr : r ∈ C)
    (h : Regular S p q r) (k : Regular S u b r) :
    rel p u C (lift q) (lift b) = 0 := by
  obtain ⟨a,d,e⟩ := (lifts h.pq).span ((dl _ _ _).mpr h.col)
  have eq := (rm hc).mpr hr
  have f := (dl _ _ _).mpr k.col
  rw [e,dc] at eq
  rw [e,← jd,dc,jd,jd] at f
  have nd : d ≠ 0 := by
    intro hd
    exact (lifts h.pr).ne_scaled a (by rw [e,hd]; simp [comb,Homogeneous.scale])
  apply mul_left_cancel₀ nd
  unfold rel
  linear_combination dot (row C) (lift p)*f - det (lift u) (lift b) (lift p)*eq

theorem rel_diag {u : Point} (a : IsLine A) (hp : p ∈ A) (hu : u ∈ A) (n : p ≠ u) :
    rel p u C O O = 0 ↔ On O C ∨ On O A := by
  rw [rel,det_repeat_right,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero,← det_cycle,
    ← on_iff a hp hu n]
  rfl

abbrev Bi := Homogeneous → Homogeneous → ℝ
def Bil (F : Bi) := ∀ P Q R T a b c d, F (comb P Q a b) (comb R T c d) =
  a*c*F P R + a*d*F P T + b*c*F Q R + b*d*F Q T

theorem bil (p u C) : Bil (rel p u C) := by
  intro P Q R T a b c d
  simp only [rel,dc,← jd]
  simp only [dot,comb,joinRow]
  ring

structure Window (A : Set Point) (x y z w : Point) : Prop where
  line : IsLine A
  mem : x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ w ∈ A
  ne : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

def Fits (F : Bi) (x y z w : Point) :=
  F (lift x) (lift y) = 0 ∧ F (lift y) (lift z) = 0 ∧ F (lift z) (lift w) = 0 ∧
    F (lift y) (lift y) ≠ 0

theorem Window.unique {w : Point} {F G : Bi} (h : Window A x y z w)
    (f : Bil F) (g : Bil G) (u : Fits F x y z w) (v : Fits G x y z w)
    (ho : On O A) : F O O = 0 → G O O = 0 := by
  obtain ⟨hx,hy,hz,hw⟩ := h.mem
  obtain ⟨xy,xz,yz,yw,zw⟩ := h.ne
  obtain ⟨i,j,ni,_,e⟩ := coords h.line hx hy xy hz xz yz
  obtain ⟨k,l,_,nl,d⟩ := coords h.line hy hz yz hw yw zw
  have coeff (H : Bi) (b : Bil H) (t : Fits H x y z w) :
      i*l*H (lift x) (lift z) + j*k*H (lift y) (lift y) = 0 := by
    have eq := b (lift x) (lift y) (lift y) (lift z) i j k l
    rw [← e,← d,t.1,t.2.1,t.2.2.1] at eq
    linear_combination -eq
  have eq : G (lift y) (lift y) * F (lift x) (lift z) =
      F (lift y) (lift y) * G (lift x) (lift z) := by
    apply mul_left_cancel₀ (mul_ne_zero ni nl)
    linear_combination G (lift y) (lift y)*coeff F f u - F (lift y) (lift y)*coeff G g v
  obtain ⟨a,b,ab⟩ := (lifts xy).span ((on_iff h.line hx hy xy).mp ho)
  obtain ⟨c,d,cd⟩ := (lifts yz).span ((on_iff h.line hy hz yz).mp ho)
  have ff := f (lift x) (lift y) (lift y) (lift z) a b c d
  have gg := g (lift x) (lift y) (lift y) (lift z) a b c d
  rw [← ab,← cd,u.1,u.2.1] at ff
  rw [← ab,← cd,v.1,v.2.1] at gg
  intro n
  rw [n] at ff
  apply mul_left_cancel₀ u.2.2.2
  linear_combination F (lift y) (lift y)*gg - G (lift y) (lift y)*ff - a*d*eq

end Orchard.RealRows.TheoremC.Pencil
