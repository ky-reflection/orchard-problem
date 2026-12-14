import Orchard.ProjectiveCubic

/-!
# The symmetric chord and tangent operation

The points used here are the smooth projective points. Repeated
arguments use the tangent, and a third copy of a point is allowed
precisely when its tangent has no other smooth point on the cubic.
The proof of existence supplies that intersection explicitly.
-/

noncomputable section
open scoped Classical

namespace Orchard.ProjectiveCubic

open Homogeneous (det lift)
open OrchardPlane (Form)

structure Curve where
  F : Form ℝ
  full : F.full
  noLine : F.noLine

/-- A unique coordinate representative for each smooth projective point. -/
structure Pt (C : Curve) where
  rep : Homogeneous
  normal : Normal rep
  zero : value C.F rep = 0
  smooth : Smooth C.F rep

variable {C : Curve} {p q r s : Pt C} {P Q : Homogeneous} {a b c : ℝ}

@[ext] theorem Pt.ext (h : p.rep = q.rep) : p = q := by
  cases p
  cases q
  simp_all

theorem Pt.independent (hne : p ≠ q) : Independent p.rep q.rep :=
  independent_of_ne p.normal q.normal (fun h => hne (Pt.ext h))

theorem Pt.eq_of_scale (h : q.rep = p.rep.scale a) : p = q :=
  Pt.ext (normal_unique p.normal q.normal h)

def affinePoint (C : Curve) (x : Point) (hz : C.F.value x.1 x.2 = 0) (hs : C.F.smooth x) :
    Pt C :=
  ⟨lift x,normal_lift x,by rw [value_lift,hz],(smooth_lift hz).mpr hs⟩

theorem point_exists (C : Curve) (hv : P.Valid) (hz : value C.F P = 0) (hs : Smooth C.F P) :
    ∃ p : Pt C, ∃ a : ℝ, a ≠ 0 ∧ p.rep = P.scale a := by
  obtain ⟨a,ha,hn⟩ := exists_normal hv
  exact ⟨⟨P.scale a,hn,by rw [value_scale,hz,mul_zero],hs.scale ha⟩,a,ha,rfl⟩

theorem Independent.same_left (h : Independent P Q) (hc : c ≠ 0)
    (he : P = (comb P Q a b).scale c) : b = 0 := by
  obtain ⟨T,hT⟩ := h.symm
  have ht : det ((comb P Q a b).scale c) P T = 0 := by rw [← he,det_repeat]
  rw [det_scale_left,det_comb,det_repeat,mul_zero,zero_add] at ht
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hc)).resolve_right hT

theorem Independent.same_right (h : Independent P Q) (hc : c ≠ 0)
    (he : Q = (comb P Q a b).scale c) : a = 0 := by
  rw [comb_flip] at he
  exact h.symm.same_left hc he

def Flex (p : Pt C) : Prop := ∀ q : Pt C, D C.F p.rep q.rep = 0 → p = q

/-- The conditions are symmetric and retain all multiplicities. -/
structure Triple (p q r : Pt C) : Prop where
  line : det p.rep q.rep r.rep = 0
  first : p = q → D C.F p.rep r.rep = 0
  second : p = r → D C.F p.rep q.rep = 0
  third : q = r → D C.F q.rep p.rep = 0
  flex : p = q → p = r → Flex p

theorem Triple.swap (h : Triple p q r) : Triple q p r where
  line := by rw [det_flip,h.line,neg_zero]
  first := by rintro rfl; exact h.first rfl
  second := h.third
  third := h.second
  flex := by rintro rfl; exact h.flex rfl

theorem Triple.swap_last (h : Triple p q r) : Triple p r q where
  line := by rw [det_cycle,det_flip,← det_cycle,h.line,neg_zero]
  first := h.second
  second := h.first
  third := by rintro rfl; exact h.third rfl
  flex := fun h₁ h₂ => h.flex h₂ h₁

theorem Triple.of_distinct (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : det p.rep q.rep r.rep = 0) : Triple p q r :=
  ⟨h,fun he => (hpq he).elim,fun he => (hpr he).elim,fun he => (hqr he).elim,
    fun he => (hpq he).elim⟩

theorem Triple.linear (h : Triple p q r) (hpq : p ≠ q) :
    ∃ a b : ℝ, r.rep = comb p.rep q.rep a b ∧
      a * D C.F p.rep q.rep + b * D C.F q.rep p.rep = 0 := by
  obtain ⟨a,b,he⟩ := (Pt.independent hpq).span h.line
  refine ⟨a,b,he,?_⟩
  by_cases ha : a = 0
  · rw [ha,comb_zero_left] at he
    rw [ha,h.third (Pt.eq_of_scale he)]
    ring1
  by_cases hb : b = 0
  · rw [hb,comb_zero_right] at he
    rw [hb,h.second (Pt.eq_of_scale he)]
    ring1
  have hz := r.zero
  rw [he,value_comb,p.zero,q.zero] at hz
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination hz

theorem Triple.unique_secant (h : Triple p q r) (h' : Triple p q s) (hpq : p ≠ q) :
    r = s := by
  obtain ⟨a,b,he,hl⟩ := h.linear hpq
  obtain ⟨c,d,he',hl'⟩ := h'.linear hpq
  have hx : a*d-b*c = 0 := by
    rcases secant_nonzero C.full C.noLine (Pt.independent hpq) p.zero q.zero with hp | hq
    · apply mul_right_cancel₀ hp
      linear_combination d*hl - b*hl'
    · apply mul_right_cancel₀ hq
      linear_combination a*hl' - c*hl
  by_contra hne
  obtain ⟨T,hT⟩ := Pt.independent hne
  exact hT (by rw [he,he',det_comb_comb,hx,zero_mul])

theorem Triple.unique (h : Triple p q r) (h' : Triple p q s) : r = s := by
  by_cases hpq : p = q
  · subst q
    by_cases hpr : p = r
    · exact hpr.symm.trans (h.flex rfl hpr s (h'.first rfl))
    by_cases hps : p = s
    · exact (h'.flex rfl hps r (h.first rfl)).symm.trans hps
    by_contra hrs
    have hu := Triple.of_distinct hpr hps hrs
      (tangent_det p.zero p.smooth (h.first rfl) (h'.first rfl))
    exact hps (h.swap_last.unique_secant hu hpr)
  · exact h.unique_secant h' hpq

theorem secant_triple (hpq : p ≠ q) :
    ∃ r : Pt C, Triple p q r ∧
      ∃ a : ℝ, a ≠ 0 ∧ r.rep = (secant C.F p.rep q.rep).scale a := by
  have hi := Pt.independent hpq
  obtain ⟨hv,hz,hs⟩ := secant_data C.full C.noLine hi p.zero q.zero p.smooth q.smooth
  obtain ⟨r,a,ha,he⟩ := point_exists C hv hz hs
  refine ⟨r,⟨?_,fun h => (hpq h).elim,?_,?_,fun h => (hpq h).elim⟩,a,ha,he⟩
  · rw [he,det_scale_right,secant,det_on_span,mul_zero]
  · rintro rfl
    exact neg_eq_zero.mp (hi.same_left ha he)
  · rintro rfl
    exact hi.same_right ha he

theorem flex_of_direction (hi : Independent p.rep Q)
    (ht : D C.F p.rep Q = 0) (hd : D C.F Q p.rep = 0) : Flex p := by
  have hn := (tangent_nonzero C.full C.noLine hi p.zero ht).resolve_right (not_not.mpr hd)
  intro q hq
  obtain ⟨a,b,he⟩ := hi.span (tangent_det p.zero p.smooth ht hq)
  have hz := q.zero
  rw [he,value_comb,p.zero,ht,hd] at hz
  have hb : b = 0 := by
    by_contra hb
    exact mul_ne_zero (pow_ne_zero 3 hb) hn (by simpa only [mul_zero,zero_add] using hz)
  rw [hb,comb_zero_right] at he
  exact Pt.eq_of_scale he

theorem tangent_triple (hi : Independent p.rep Q) (ht : D C.F p.rep Q = 0) :
    ∃ r : Pt C, Triple p p r ∧
      ∃ a : ℝ, a ≠ 0 ∧ r.rep = (residual C.F p.rep Q).scale a := by
  obtain ⟨hv,hz,hs,hd⟩ := residual_data C.full C.noLine hi p.zero p.smooth ht
  obtain ⟨r,a,ha,he⟩ := point_exists C hv hz hs
  have hp : D C.F p.rep p.rep = 0 := by rw [D_self,p.zero,mul_zero]
  refine ⟨r,⟨det_repeat _ _,?_,fun _ => hp,fun _ => hp,?_⟩,a,ha,he⟩
  · intro _
    rw [he,D_scale_right,hd,mul_zero]
  · intro _ hpr
    subst r
    exact flex_of_direction hi ht (neg_eq_zero.mp (hi.same_left ha he))

theorem triple_exists (p q : Pt C) : ∃ r, Triple p q r := by
  by_cases h : p = q
  · subst q
    obtain ⟨_,hi,ht⟩ := tangent_direction p.zero p.normal.valid p.smooth
    obtain ⟨r,hr,_⟩ := tangent_triple hi ht
    exact ⟨r,hr⟩
  · obtain ⟨r,hr,_⟩ := secant_triple h
    exact ⟨r,hr⟩

def star (p q : Pt C) : Pt C := Classical.choose (triple_exists p q)

theorem triple_star (p q : Pt C) : Triple p q (star p q) :=
  Classical.choose_spec (triple_exists p q)

theorem star_eq_iff : star p q = r ↔ Triple p q r :=
  ⟨fun he => he ▸ triple_star p q,fun h => (triple_star p q).unique h⟩

theorem star_comm (p q : Pt C) : star p q = star q p :=
  star_eq_iff.mpr (triple_star q p).swap

@[simp] theorem star_star (p q : Pt C) : star p (star p q) = q :=
  star_eq_iff.mpr (triple_star p q).swap_last

@[simp] theorem star_star_right (p q : Pt C) : star (star p q) q = p := by
  rw [star_comm,star_comm p q,star_star]

theorem star_injective (p : Pt C) : Function.Injective (star p) :=
  Function.LeftInverse.injective (show Function.LeftInverse (star p) (star p) from star_star p)

theorem star_collinear (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    star p q = r ↔ det p.rep q.rep r.rep = 0 :=
  star_eq_iff.trans ⟨Triple.line, Triple.of_distinct hpq hpr hqr⟩

theorem star_secant (h : p ≠ q) :
    ∃ a : ℝ, a ≠ 0 ∧ (star p q).rep = (secant C.F p.rep q.rep).scale a := by
  obtain ⟨r,hr,hs⟩ := secant_triple h
  rwa [star_eq_iff.mpr hr]

theorem star_tangent (hi : Independent p.rep Q) (ht : D C.F p.rep Q = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ (star p p).rep = (residual C.F p.rep Q).scale a := by
  obtain ⟨r,hr,hs⟩ := tangent_triple hi ht
  rwa [star_eq_iff.mpr hr]

theorem star_tangent_iff (hpq : p ≠ q) :
    star p p = q ↔ D C.F p.rep q.rep = 0 := by
  constructor
  · intro h
    exact (star_eq_iff.mp h).first rfl
  · intro h
    exact star_eq_iff.mpr ⟨det_repeat _ _,fun _ => h,
      fun he => (hpq he).elim,fun he => (hpq he).elim,fun _ he => (hpq he).elim⟩

theorem star_flex_iff : star p p = p ↔ Flex p := by
  constructor
  · intro h
    exact (star_eq_iff.mp h).flex rfl rfl
  · intro h
    exact h _ ((triple_star p p).first rfl) |>.symm

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.Triple.unique
#print axioms Orchard.ProjectiveCubic.triple_exists
#print axioms Orchard.ProjectiveCubic.star_comm
#print axioms Orchard.ProjectiveCubic.star_star
#print axioms Orchard.ProjectiveCubic.star_collinear
#print axioms Orchard.ProjectiveCubic.star_secant
#print axioms Orchard.ProjectiveCubic.star_tangent
#print axioms Orchard.ProjectiveCubic.star_tangent_iff
#print axioms Orchard.ProjectiveCubic.star_flex_iff
