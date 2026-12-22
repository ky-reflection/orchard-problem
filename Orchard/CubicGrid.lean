import Orchard.CubicStar
import triples.orchard_grid

/-!
# The eight distinct points of a chord grid

Use the two products of three lines in a pencil with the given cubic.
Comparing coefficients on the last row locates the residual intersection
on the last column. This also works when the residual point coincides
with an endpoint or lies at infinity.
-/

noncomputable section
open scoped Classical

namespace Orchard.ProjectiveCubic
open Homogeneous (det lift)
open OrchardPlane (Form Line product many_ordered)

variable {C : Curve} {F G H : Form ℝ} {P Q R T : Homogeneous}
  {p q r s u v w x : Pt C}

theorem Independent.same_line (h : Independent P Q) (h' : Independent R T)
    (hr : det P Q R = 0) (ht : det P Q T = 0) (Z : Homogeneous) :
    det R T Z = 0 ↔ det P Q Z = 0 := by
  obtain ⟨a,b,rfl⟩ := h.span hr
  obtain ⟨c,d,rfl⟩ := h.span ht
  obtain ⟨U,hU⟩ := h'
  rw [det_comb_comb] at hU ⊢
  exact mul_eq_zero_iff_left (left_ne_zero_of_mul hU)

theorem common_intersection (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s)
    (hpu : det p.rep q.rep u.rep = 0) (hpv : det p.rep q.rep v.rep = 0)
    (hru : det r.rep s.rep u.rep = 0) (hrv : det r.rep s.rep v.rep = 0) :
    u = v := by
  by_contra huv
  have h₁ := (Pt.independent hpq).same_line (Pt.independent huv) hpu hpv
  have h₂ := (Pt.independent hrs).same_line (Pt.independent huv) hru hrv
  have e₁ := (star_collinear hpq hpr hqr).mpr
    ((h₁ _).mp ((h₂ _).mpr (det_repeat_outer _ _)))
  have e₂ := (star_collinear hpq hps hqs).mpr
    ((h₁ _).mp ((h₂ _).mpr (det_repeat_right _ _)))
  exact hrs (e₁.symm.trans e₂)

theorem det_comb_last (P Q R T : Homogeneous) (a b : ℝ) :
    det P Q (comb R T a b) = a*det P Q R + b*det P Q T := by
  rw [← det_cycle,det_comb,det_cycle R P Q,det_cycle T P Q]

/-- Homogenization of any identity in an affine pencil. -/
private theorem value_poly (F : Form ℝ) (x y : ℝ) :
    OrchardPlane.Deg 3 (fun z => value F ⟨x,y,z⟩) := by
  rw [show (fun z => value F ⟨x,y,z⟩) = fun z =>
    ((F.c00*z+(F.c10*x+F.c01*y))*z+(F.c20*x^2+F.c11*x*y+F.c02*y^2))*z +
      (F.c30*x^3+F.c21*x^2*y+F.c12*x*y^2+F.c03*y^3) by
        funext z; dsimp only [value]; ring1]
  exact OrchardPlane.cubic_poly _ _ _ _

theorem homogeneous_pencil (h : OrchardPlane.inPencil F G H) :
    ∃ a b : ℝ, ∀ Z : Homogeneous, value H Z = a*value F Z + b*value G Z := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨a,b,?_⟩
  rintro ⟨x,y,z⟩
  apply sub_eq_zero.mp
  apply OrchardPlane.unique_off many_ordered
    ((value_poly H x y).poly.sub (((value_poly F x y).scale a).poly.add
      ((value_poly G x y).scale b).poly)) 0 _ z
  intro t ht
  have hs : (⟨x,y,t⟩ : Homogeneous) = (lift (x/t,y/t)).scale t := by
    simp [lift, Homogeneous.scale, mul_div_cancel₀ _ ht]
  apply sub_eq_zero.mpr
  rw [hs,value_scale,value_scale,value_scale,value_lift,value_lift,value_lift,he]
  ring1

def join (P Q : Homogeneous) : Line ℝ :=
  ⟨P.y*Q.z-Q.y*P.z, Q.x*P.z-P.x*Q.z, P.x*Q.y-Q.x*P.y⟩

def evalLine (l : Line ℝ) (Z : Homogeneous) := l.a*Z.x + l.b*Z.y + l.c*Z.z

theorem eval_join (P Q Z : Homogeneous) : evalLine (join P Q) Z = det P Q Z := by
  dsimp only [evalLine,join,det]
  ring1

theorem join_valid (hp : p.rep.z = 1) (hq : q.rep.z = 1) (hne : p ≠ q) :
    (join p.rep q.rep).valid := by
  simp only [Line.valid,join,hp,hq,mul_one,ne_eq,sub_eq_zero]
  by_cases hy : p.rep.y = q.rep.y
  · exact Or.inr fun hx => hne (Pt.ext (Homogeneous.ext hx.symm hy (hp.trans hq.symm)))
  · exact Or.inl hy

theorem value_product (l m n : Line ℝ) (Z : Homogeneous) :
    value (product l m n) Z = evalLine l Z * evalLine m Z * evalLine n Z := by
  dsimp only [value,product,evalLine]
  ring1

def rowProduct (p q r s u v : Pt C) : Form ℝ :=
  product (join p.rep q.rep) (join r.rep s.rep) (join u.rep v.rep)

theorem row_value (p q r s u v : Pt C) (Z : Homogeneous) :
    value (rowProduct p q r s u v) Z =
      det p.rep q.rep Z * det r.rep s.rep Z * det u.rep v.rep Z := by
  rw [rowProduct,value_product,eval_join,eval_join,eval_join]

private theorem different_rows (C : Curve) {l : Line ℝ} (hl : l.valid) (m n : Line ℝ) :
    OrchardPlane.differentForms C.F (product l m n) := by
  intro a b ha _
  have hz : ∃ x y, l.val x y = 0 := by
    rcases hl with h | h
    · exact ⟨-l.c/l.a,0,by rw [Line.val,mul_div_cancel₀ _ h]; ring1⟩
    · exact ⟨0,-l.c/l.b,by rw [Line.val,mul_div_cancel₀ _ h]; ring1⟩
  obtain ⟨x,y,hxy⟩ := hz
  obtain ⟨t,ht⟩ := C.noLine x y l.b (-l.a)
    (hl.symm.imp id neg_ne_zero.mpr)
  have he : l.val (x+l.b*t) (y+ -l.a*t) = 0 := by
    unfold Line.val at hxy ⊢
    linear_combination hxy
  refine ⟨x+l.b*t,y+ -l.a*t,?_⟩
  rw [OrchardPlane.product_val,he,zero_mul,zero_mul,mul_zero]
  exact mul_ne_zero ha ht

def affineCoords (p : Pt C) : Point := (p.rep.x,p.rep.y)

theorem lift_affineCoords (h : p.rep.z = 1) : lift (affineCoords p) = p.rep :=
  Homogeneous.ext rfl rfl h.symm

/-- Four initial secants give the eight zero conditions. The last
    intersection is left as an unknown. -/
structure Grid (p q r s u v w x : Pt C) : Prop where
  row₁ : star p q = u
  row₂ : star r s = v
  col₁ : star p r = w
  col₂ : star q s = x
  distinct : [p,q,r,s,u,v,w,x].Nodup
  affine : ∀ t ∈ [p,q,r,s,u,v,w,x], t.rep.z = 1

theorem Grid.transpose (h : Grid p q r s u v w x) : Grid p r q s w x u v where
  row₁ := h.col₁
  row₂ := h.col₂
  col₁ := h.row₁
  col₂ := h.row₂
  distinct := by
    have hd := h.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd ⊢
    grind
  affine := by
    intro t ht
    apply h.affine
    simp only [List.mem_cons,List.not_mem_nil] at ht ⊢
    grind

theorem Grid.pencil (h : Grid p q r s u v w x) :
    OrchardPlane.inPencil C.F (rowProduct p r q s u v) (rowProduct p q r s w x) := by
  have hd := h.distinct
  have hf := h.affine
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd hf
  have h₁ : (join p.rep r.rep).valid := join_valid (by grind) (by grind) (by grind)
  have h₂ : (join q.rep s.rep).valid := join_valid (by grind) (by grind) (by grind)
  have h₃ : (join u.rep v.rep).valid := join_valid (by grind) (by grind) (by grind)
  let L := [p,q,r,s,u,v,w,x]
  have hn : (L.map affineCoords).Nodup := by
    apply h.distinct.map_on
    intro a ha b hb he
    apply Pt.ext
    rw [← lift_affineCoords (h.affine a ha), ← lift_affineCoords (h.affine b hb), he]
  apply OrchardPlane.affine_pencil many_ordered C.full C.noLine
    (OrchardPlane.product_full many_ordered h₁ h₂ h₃)
    (different_rows C h₁ _ _) (L.map affineCoords) hn (by simp [L])
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  change C.F.value (affineCoords t).1 (affineCoords t).2 = 0 ∧
    (rowProduct p r q s u v).value (affineCoords t).1 (affineCoords t).2 = 0 ∧
    (rowProduct p q r s w x).value (affineCoords t).1 (affineCoords t).2 = 0
  rw [← value_lift C.F (affineCoords t),
    ← value_lift (rowProduct p r q s u v) (affineCoords t),
    ← value_lift (rowProduct p q r s w x) (affineCoords t), lift_affineCoords (h.affine _ ht),
    t.zero,row_value,row_value]
  have h₄ := (star_eq_iff.mp h.row₁).line
  have h₅ := (star_eq_iff.mp h.row₂).line
  have h₆ := (star_eq_iff.mp h.col₁).line
  have h₇ := (star_eq_iff.mp h.col₂).line
  simp only [L,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h₄,h₅,h₆,h₇]

/-- Restriction to the last column gives an identity of binary cubics.
    Evaluate it at two parameter values to locate the third point. -/
theorem Grid.last_column (h : Grid p q r s u v w x) :
    det w.rep x.rep (star u v).rep = 0 := by
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  have h₁ := (star_eq_iff.mp h.row₁).line
  have h₂ := (star_eq_iff.mp h.row₂).line
  have h₃ : det p.rep q.rep v.rep ≠ 0 := by
    intro hz
    have he := (star_collinear (show p ≠ q by grind) (show p ≠ v by grind)
      (show q ≠ v by grind)).mpr hz
    have := h.row₁
    grind
  have h₄ : det r.rep s.rep u.rep ≠ 0 := by
    intro hz
    have he := (star_collinear (show r ≠ s by grind) (show r ≠ u by grind)
      (show s ≠ u by grind)).mpr hz
    have := h.row₂
    grind
  obtain ⟨a,b,he⟩ := homogeneous_pencil h.pencil
  have he' (t : ℝ) := he (comb u.rep v.rep 1 t)
  simp only [row_value,det_on_span,mul_zero,add_zero] at he'
  simp only [det_comb_last,h₁,h₂,value_comb,u.zero,v.zero] at he'
  obtain ⟨c,_,hc⟩ := star_secant (show u ≠ v by grind)
  rw [hc,det_scale_right,secant,det_comb_last]
  apply mul_eq_zero_of_right
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero h₃ h₄))
  linear_combination
    (D C.F v.rep u.rep - D C.F u.rep v.rep) * he' 1 -
    (D C.F u.rep v.rep + D C.F v.rep u.rep) * he' (-1)

theorem Grid.medial (h : Grid p q r s u v w x) : star u v = star w x := by
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  exact common_intersection (show u ≠ v by grind) (show w ≠ x by grind)
    (by grind) (by grind) (by grind) (by grind)
    (triple_star u v).line h.transpose.last_column h.last_column (triple_star w x).line

theorem star_medial_of_grid (p q r s : Pt C)
    (hd : [p,q,r,s,star p q,star r s,star p r,star q s].Nodup)
    (hf : ∀ t ∈ [p,q,r,s,star p q,star r s,star p r,star q s], t.rep.z = 1) :
    star (star p q) (star r s) = star (star p r) (star q s) :=
  Grid.medial (p := p) (q := q) (r := r) (s := s) ⟨rfl,rfl,rfl,rfl,hd,hf⟩

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.common_intersection
#print axioms Orchard.ProjectiveCubic.homogeneous_pencil
#print axioms Orchard.ProjectiveCubic.Grid.pencil
#print axioms Orchard.ProjectiveCubic.Grid.last_column
#print axioms Orchard.ProjectiveCubic.star_medial_of_grid
