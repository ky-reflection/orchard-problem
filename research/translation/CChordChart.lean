import Orchard.ConicSections

/-! Coordinates for a pencil of chords. An exterior centre acts on the
conic parameter by a nonsingular symmetric bilinear equation. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Chords

structure Matrix where
  a : ℝ
  b : ℝ
  c : ℝ

def Matrix.det (m : Matrix) := m.b*m.b - m.a*m.c
def Matrix.rel (m : Matrix) (s t : ℝ) := m.a*s*t - m.b*(s+t) + m.c = 0

structure Chart (Q : Quad) (o : Point) where
  m : Point → Matrix
  param : Point → ℝ
  inj : ∀ {x y}, Q.On x → x ≠ o → Q.On y → y ≠ o → param x = param y → x = y
  nonsing : ∀ z, ¬ Q.On z → (m z).det ≠ 0
  chord : ∀ {S z x y}, Regular S z x y → Q.On x → x ≠ o → Q.On y → y ≠ o →
    (m z).rel (param x) (param y)
  locus : ∀ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) →
    ∃ l, IsLine l ∧ ∀ p, A*(m p).a+B*(m p).b+C*(m p).c = 0 → p ∈ l

variable {o : Point} {Q : Quad}

private def dx (Q : Quad) (o : Point) := 2*Q.c20*o.1+Q.c11*o.2+Q.c10
private def dy (Q : Quad) (o : Point) := 2*Q.c02*o.2+Q.c11*o.1+Q.c01
private def lead (Q : Quad) (a b : ℝ) := Q.c20*a*a+Q.c11*a*b+Q.c02*b*b
private def mix (Q : Quad) (a b : ℝ) := 2*Q.c20*a*b+Q.c11*(b*b-a*a)-2*Q.c02*a*b
private def norm (a b : ℝ) := a*a+b*b
private def U (o : Point) (a b : ℝ) (p : Point) := a*(p.1-o.1)+b*(p.2-o.2)
private def V (o : Point) (a b : ℝ) (p : Point) := b*(p.1-o.1)-a*(p.2-o.2)
private def matrix (Q : Quad) (o : Point) (a b : ℝ) (p : Point) : Matrix :=
  let k := lead Q b (-a)
  ⟨U o a b p,k*V o a b p,
    -k*(lead Q a b * U o a b p + mix Q a b * V o a b p + norm a b ^ 2)⟩

private theorem expand (Q : Quad) (o p : Point) :
    Q.value p.1 p.2 = Q.value o.1 o.2 + U o (dx Q o) (dy Q o) p +
      lead Q (p.1-o.1) (p.2-o.2) := by
  unfold Quad.value U dx dy lead
  ring

private theorem determinant (Q : Quad) (o p : Point) (a b : ℝ) :
    (matrix Q o a b p).det =
      lead Q b (-a) * norm a b ^ 2 * (U o a b p + lead Q (p.1-o.1) (p.2-o.2)) := by
  have e : lead Q b (-a) * (V o a b p)^2 + lead Q a b * (U o a b p)^2 +
      mix Q a b * U o a b p * V o a b p =
      norm a b ^ 2 * lead Q (p.1-o.1) (p.2-o.2) := by
    unfold U V mix norm lead
    ring
  simp only [Matrix.det,matrix]
  linear_combination lead Q b (-a) * e

private theorem tangent (h : Q.LineFree) (ho : Q.On o) {p : Point} (hp : Q.On p)
    (ne : p ≠ o) : U o (dx Q o) (dy Q o) p ≠ 0 := by
  intro e
  have he := expand Q o p
  rw [ho,hp,e,zero_add,zero_add] at he
  apply h.leading_ne ho hp ne.symm
  unfold Quad.leading
  unfold lead at he
  linear_combination -he

private theorem plane (Q : Quad) (o : Point) (a b : ℝ)
    (hn : norm a b ≠ 0) (hk : lead Q b (-a) ≠ 0)
    (A B C : ℝ) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∃ l, IsLine l ∧ ∀ p, A*(matrix Q o a b p).a + B*(matrix Q o a b p).b +
      C*(matrix Q o a b p).c = 0 → p ∈ l := by
  let k := lead Q b (-a)
  let r := A-C*k*lead Q a b
  let s := B*k-C*k*mix Q a b
  let x := r*a+s*b
  let y := r*b-s*a
  let z := x*o.1+y*o.2+C*k*norm a b ^ 2
  have eq (p : Point) : A*(matrix Q o a b p).a + B*(matrix Q o a b p).b +
      C*(matrix Q o a b p).c = x*p.1+y*p.2-z := by
    simp only [matrix,U,V,z,x,y,r,s,k]
    ring
  by_cases nz : x ≠ 0 ∨ y ≠ 0
  · exact ⟨linearLine x y z,isLine_iff_linear.mpr ⟨x,y,z,nz,rfl⟩,
      fun p he => mem_linearLine.mpr (sub_eq_zero.mp ((eq p).symm.trans he))⟩
  push Not at nz
  obtain ⟨hx,hy⟩ := nz
  refine ⟨linearLine 1 0 0,isLine_iff_linear.mpr ⟨1,0,0,.inl one_ne_zero,rfl⟩,?_⟩
  intro p he
  rw [eq,hx,hy] at he
  have hz : C*k*norm a b ^ 2 = 0 := by unfold z at he; rw [hx,hy] at he; linarith
  have hnC : C = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hn))).resolve_right hk
  have hr : r = 0 := by
    apply (mul_eq_zero.mp (show r*norm a b = 0 by
      unfold x at hx; unfold y at hy; unfold norm; linear_combination a*hx + b*hy)).resolve_right hn
  have hs : s = 0 := by
    apply (mul_eq_zero.mp (show s*norm a b = 0 by
      unfold x at hx; unfold y at hy; unfold norm; linear_combination b*hx - a*hy)).resolve_right hn
  simp only [r,s,hnC,zero_mul,sub_zero] at hr hs
  exact (h.elim (fun e => e hr) (fun e => e.elim
    (fun ne => ne ((mul_eq_zero.mp hs).resolve_right hk)) (fun ne => ne hnC))).elim

private theorem matrix_rel {m : Matrix} {s t : ℝ} (ha : m.a ≠ 0)
    (hd : m.det = 0) (e : m.b / m.a = s) : m.rel s t := by
  have he := (div_eq_iff ha).mp e
  unfold Matrix.det at hd
  unfold Matrix.rel
  apply mul_left_cancel₀ ha
  rw [mul_zero]
  linear_combination -hd + (m.b - m.a*t)*he

private theorem along_rel (Q : Quad) (o : Point) (a b : ℝ) {p q : Point}
    {s t : ℝ} (h1 : (matrix Q o a b p).rel s t) (h2 : (matrix Q o a b q).rel s t)
    (u : ℝ) : (matrix Q o a b (along p q u)).rel s t := by
  simp only [Matrix.rel,matrix,U,V,along] at h1 h2 ⊢
  linear_combination (1-u)*h1+u*h2

theorem chart (h : Q.LineFree) (ho : Q.On o) {p : Point} (hp : Q.On p)
    (ne : p ≠ o) : Nonempty (Chart Q o) := by
  let a := dx Q o
  let b := dy Q o
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! e
    apply tangent h ho hp ne
    change U o a b p = 0
    simp [U,e.1,e.2]
  have hn : norm a b ≠ 0 := by
    unfold norm
    rcases nz with e|e <;> nlinarith [sq_pos_of_ne_zero e]
  have hk : lead Q b (-a) ≠ 0 := by
    intro eq
    obtain ⟨t,ht⟩ := h o.1 o.2 b (-a) (nz.symm.imp_right neg_ne_zero.mpr)
    apply ht
    rw [expand Q o (o.1+b*t,o.2 + -a*t),ho]
    change 0 + U o a b (o.1+b*t,o.2 + -a*t) + lead Q (o.1+b*t-o.1) (o.2 + -a*t-o.2) = 0
    simp only [U,lead] at eq ⊢
    linear_combination t^2 * eq
  let m := matrix Q o a b
  have hd (z : Point) : (m z).det = lead Q b (-a) * norm a b ^ 2 * Q.value z.1 z.2 := by
    rw [expand Q o z,ho,zero_add]
    exact determinant Q o z a b
  let f := fun x => (m x).b / (m x).a
  have hr (x) (hx : Q.On x) (ex : x ≠ o) (t : ℝ) : (m x).rel (f x) t := by
    apply matrix_rel (tangent h ho hx ex) _ rfl
    rw [hd,hx,mul_zero]
  refine ⟨⟨m,f,?_,?_,?_,plane Q o a b hn hk⟩⟩
  · intro x y hx ex hy ey he
    obtain ⟨l,hl,hline⟩ := plane Q o a b hn hk (f x) (-1) 0 (.inr (.inl (by norm_num)))
    have hit (z) (hz : Q.On z) (ez : z ≠ o) (e : f z = f x) : z ∈ l := by
      apply hline
      have hb : (m z).b = f x * (m z).a := (div_eq_iff (tangent h ho hz ez)).mp e
      change f x * (m z).a + -1*(m z).b + 0*(m z).c = 0
      linarith
    have hl' : o ∈ l := hline o (by simp [matrix,U,V])
    by_contra hne
    apply h.no_three ho hx hy ex.symm ey.symm hne
    change y ∈ line o x
    rw [← line_unique hl hl' (hit x hx ex rfl) ex.symm]
    exact hit y hy ey he.symm
  · intro z hz
    rw [hd]
    exact mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 hn)) hz
  · intro S z x y r hx ex hy ey
    have e := r.swap.swap_last
    obtain ⟨u,hu⟩ := exists_param e.pq e.col
    rw [hu]
    apply along_rel Q o a b (hr x hx ex (f y)) _ u
    have ht := hr y hy ey (f x)
    unfold Matrix.rel at ht ⊢
    change (m y).a * f x * f y - (m y).b * (f x + f y) + (m y).c = 0
    linarith

#print axioms chart

end Orchard.RealRows.TheoremC.Chords
