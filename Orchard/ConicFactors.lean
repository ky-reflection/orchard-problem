import Orchard.Polar

/-!
# Line components in affine equations of degree two and three

A line on which a polynomial vanishes can be solved for one coordinate
in terms of the other. Subtracting the value on the line gives the
quotient with no division at points of the line itself.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {F : Form ℝ} {P Q : Quad} {p : Point} {l : Set Point}

def Free (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ t : ℝ, f (x+a*t) (y+b*t) ≠ 0

private theorem graph_cases {f : ℝ → ℝ → ℝ} (h : ¬ Free f) :
    (∃ u v, ∀ y, f (u*y+v) y = 0) ∨ (∃ u v, ∀ x, f x (u*x+v) = 0) := by
  obtain ⟨x,h⟩ := not_forall.mp h
  obtain ⟨y,h⟩ := not_forall.mp h
  obtain ⟨a,h⟩ := not_forall.mp h
  obtain ⟨b,h⟩ := not_forall.mp h
  obtain ⟨hab,hn⟩ := not_imp.mp h
  have he (t : ℝ) : f (x+a*t) (y+b*t) = 0 := by_contra fun ht => hn ⟨t,ht⟩
  rcases hab with ha | hb
  · refine Or.inr ⟨b/a,y-b/a*x,?_⟩
    intro s
    have hh := he ((s-x)/a)
    rw [mul_div_cancel₀ _ ha,add_sub_cancel] at hh
    rw [show b/a*s+(y-b/a*x) = y+b*((s-x)/a) by ring1]
    exact hh
  · refine Or.inl ⟨a/b,x-a/b*y,?_⟩
    intro s
    have hh := he ((s-y)/b)
    rw [mul_div_cancel₀ _ hb,add_sub_cancel] at hh
    rw [show a/b*s+(x-a/b*y) = x+a*((s-y)/b) by ring1]
    exact hh

private theorem swap_line (h : IsLine l) : IsLine {p : Point | p.swap ∈ l} := by
  obtain ⟨a,b,c,hn,rfl⟩ := isLine_iff_linear.mp h
  refine isLine_iff_linear.mpr ⟨b,a,c,hn.symm,?_⟩
  ext p
  simp [linearLine,add_comm]

private theorem graph_line (u v : ℝ) : IsLine {p : Point | p.1 = u*p.2+v} := by
  refine isLine_iff_linear.mpr ⟨1,-u,v,Or.inl one_ne_zero,?_⟩
  ext p
  simp only [Set.mem_ofPred_eq,mem_linearLine,one_mul,neg_mul]
  constructor <;> intro h <;> linear_combination h

private theorem linear_line (a b c : ℝ) (h : ∃ x y, a*x+b*y+c ≠ 0) :
    ∃ l : Set Point, IsLine l ∧ ∀ p : Point, a*p.1+b*p.2+c = 0 → p ∈ l := by
  by_cases hn : a ≠ 0 ∨ b ≠ 0
  · exact ⟨linearLine a b (-c),isLine_iff_linear.mpr ⟨a,b,-c,hn,rfl⟩,
      fun _ hp => add_eq_zero_iff_eq_neg.mp hp⟩
  have ha : a = 0 := by_contra fun h => hn (Or.inl h)
  have hb : b = 0 := by_contra fun h => hn (Or.inr h)
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨_,graph_line 0 0,?_⟩
  intro p hp
  exact (hxy (by simpa [ha,hb] using hp)).elim

namespace Quad

def On (Q : Quad) (p : Point) : Prop := Q.value p.1 p.2 = 0
def Nonzero (Q : Quad) : Prop := ∃ x y, Q.value x y ≠ 0
def LineFree (Q : Quad) : Prop := Free Q.value

def trace (Q : Quad) (S : Finset Point) : Finset Point := S.filter Q.On

@[simp] theorem mem_trace {S : Finset Point} : p ∈ Q.trace S ↔ p ∈ S ∧ Q.On p :=
  Finset.mem_filter

theorem trace_subset (Q : Quad) (S : Finset Point) : Q.trace S ⊆ S :=
  Finset.filter_subset _ _

theorem LineFree.nonzero (h : Q.LineFree) : Q.Nonzero := by
  obtain ⟨t,ht⟩ := h 0 0 1 0 (Or.inl one_ne_zero)
  exact ⟨_,_,ht⟩

def flip (Q : Quad) : Quad := ⟨Q.c02,Q.c11,Q.c20,Q.c01,Q.c10,Q.c00⟩

theorem flip_value (Q : Quad) (x y : ℝ) : Q.flip.value x y = Q.value y x := by
  dsimp only [flip,value]
  ring1

theorem Nonzero.flip (h : Q.Nonzero) : Q.flip.Nonzero := by
  obtain ⟨x,y,hxy⟩ := h
  exact ⟨y,x,by rwa [flip_value]⟩

private theorem split_graph (hQ : Q.Nonzero) (u v : ℝ)
    (hz : ∀ y, Q.value (u*y+v) y = 0) :
    ∃ l m : Set Point, IsLine l ∧ IsLine m ∧ ∀ p, Q.On p → p ∈ l ∨ p ∈ m := by
  let a := Q.c20
  let b := Q.c20*u+Q.c11
  let c := Q.c20*v+Q.c10
  have he (x y : ℝ) : Q.value x y = (x-(u*y+v)) * (a*x+b*y+c) := by
    have h := hz y
    dsimp only [value,a,b,c] at h ⊢
    linear_combination h
  obtain ⟨x,y,hxy⟩ := hQ
  rw [he] at hxy
  obtain ⟨m,hm,h⟩ := linear_line a b c ⟨x,y,right_ne_zero_of_mul hxy⟩
  refine ⟨_,m,graph_line u v,hm,?_⟩
  intro p hp
  rw [On,he,mul_eq_zero,sub_eq_zero] at hp
  exact hp.imp id (h p)

theorem split (hQ : Q.Nonzero) (hl : ¬ Q.LineFree) :
    ∃ l m : Set Point, IsLine l ∧ IsLine m ∧ ∀ p, Q.On p → p ∈ l ∨ p ∈ m := by
  rcases graph_cases hl with ⟨u,v,h⟩ | ⟨u,v,h⟩
  · exact split_graph hQ u v h
  · obtain ⟨l,m,hl,hm,hs⟩ := split_graph hQ.flip u v (fun y => by rw [flip_value,h])
    refine ⟨_,_,swap_line hl,swap_line hm,?_⟩
    intro p hp
    exact hs p.swap (by simpa only [On,flip_value,Prod.swap] using hp)

end Quad

theorem full_nonzero (hf : F.full) : ∃ x y, F.value x y ≠ 0 := by
  by_contra hn
  obtain ⟨t,ht⟩ := OrchardPlane.top_nonzero OrchardPlane.many_ordered hf
  have hz (x y : ℝ) : F.value x y = 0 := by_contra fun h => hn ⟨x,y,h⟩
  have he : 6 * F.top t =
      F.value (3*t) 3 - 3*F.value (2*t) 2 + 3*F.value t 1 - F.value 0 0 := by
    unfold Form.top Form.value
    ring1
  apply mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) ht
  rw [he,hz,hz,hz,hz]
  ring1

private def flipForm (F : Form ℝ) : Form ℝ :=
  ⟨F.c03,F.c12,F.c21,F.c30,F.c02,F.c11,F.c20,F.c01,F.c10,F.c00⟩

private theorem flip_value (F : Form ℝ) (x y : ℝ) :
    (flipForm F).value x y = F.value y x := by
  dsimp only [Form.value,flipForm]
  ring1

def quotientX (F : Form ℝ) (u v : ℝ) : Quad :=
  ⟨F.c30,F.c30*u+F.c21,F.c30*u^2+F.c21*u+F.c12,F.c30*v+F.c20,
   2*F.c30*u*v+F.c20*u+F.c21*v+F.c11,F.c30*v^2+F.c20*v+F.c10⟩

theorem quotientX_value (F : Form ℝ) (u v x y : ℝ) :
    F.value x y - F.value (u*y+v) y = (x-(u*y+v)) * (quotientX F u v).value x y := by
  dsimp only [Form.value,quotientX,Quad.value]
  ring1

private theorem split_graph (hf : ∃ x y, F.value x y ≠ 0) (u v : ℝ)
    (hz : ∀ y, F.value (u*y+v) y = 0) :
    ∃ (l : Set Point) (Q : Quad), IsLine l ∧ Q.Nonzero ∧
      ∀ p : Point, F.value p.1 p.2 = 0 → p ∈ l ∨ Q.On p := by
  have he (x y : ℝ) :
      F.value x y = (x-(u*y+v)) * (quotientX F u v).value x y := by
    simpa only [hz,sub_zero] using quotientX_value F u v x y
  refine ⟨_,quotientX F u v,graph_line u v,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := hf
    rw [he] at hxy
    exact ⟨x,y,right_ne_zero_of_mul hxy⟩
  · intro p hp
    rw [he,mul_eq_zero,sub_eq_zero] at hp
    exact hp

/-- The residual quadratic need not be irreducible or of degree two. -/
theorem line_component (hf : F.full) (hl : ¬ F.noLine) :
    ∃ (l : Set Point) (Q : Quad), IsLine l ∧ Q.Nonzero ∧
      ∀ p : Point, F.value p.1 p.2 = 0 → p ∈ l ∨ Q.On p := by
  have hn := full_nonzero hf
  rcases graph_cases hl with ⟨u,v,h⟩ | ⟨u,v,h⟩
  · exact split_graph hn u v h
  · obtain ⟨x,y,hxy⟩ := hn
    obtain ⟨l,Q,hl,hQ,he⟩ := split_graph (F := flipForm F)
      ⟨y,x,by rwa [flip_value]⟩ u v (fun t => by rw [flip_value,h])
    refine ⟨_,Q.flip,swap_line hl,hQ.flip,?_⟩
    intro p hp
    have h' := he p.swap (by simpa only [flip_value,Prod.swap] using hp)
    simpa only [Set.mem_ofPred_eq,Quad.On,Quad.flip_value,Prod.swap] using h'

end Orchard.RealRows

#print axioms Orchard.RealRows.Quad.split
#print axioms Orchard.RealRows.quotientX_value
#print axioms Orchard.RealRows.line_component
