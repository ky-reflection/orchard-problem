import research.translation.CChordChart

/-! A product of two chord maps is determined projectively by three
input/output pairs. A nonidentity product restricts the first centre
to a fixed line, independent of the intermediate triple. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Chords

structure Mob where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mob.det (M : Mob) := M.a*M.d-M.b*M.c
def Mob.maps (M : Mob) (x y : ℝ) := M.a*x+M.b = (M.c*x+M.d)*y

def product (m n : Matrix) : Mob :=
  ⟨n.b*m.b-n.c*m.a,n.c*m.b-n.b*m.c,n.a*m.b-n.b*m.a,n.b*m.b-n.a*m.c⟩

variable {m n : Matrix} {x y z : ℝ} {M N : Mob}

theorem det_product (m n : Matrix) : (product m n).det = m.det * n.det := by
  simp only [Mob.det,product,Matrix.det]
  ring

theorem maps_product (h : m.rel x y) (g : n.rel z y) : (product m n).maps x z := by
  simp only [Matrix.rel,Mob.maps,product] at *
  linear_combination (n.a*z-n.b)*h - (m.a*x-m.b)*g

def Mob.test (M : Mob) (m : Matrix) := M.b*m.a + (M.a-M.d)*m.b - M.c*m.c

theorem test_product (m n : Matrix) : (product m n).test m = 0 := by
  simp only [Mob.test,product]
  ring

theorem nontrivial (hm : M.det ≠ 0) (h : M.maps x y) (ne : x ≠ y) :
    M.b ≠ 0 ∨ M.a - M.d ≠ 0 ∨ -M.c ≠ 0 := by
  by_contra! e
  obtain ⟨b,a,c⟩ := e
  rw [sub_eq_zero] at a
  have ec : M.c = 0 := by linarith
  have hd : M.d ≠ 0 := by intro e; simp [Mob.det,e,b] at hm
  apply ne
  apply mul_left_cancel₀ hd
  simpa [Mob.maps,b,a,ec] using h

private def cross (M N : Mob) (x : ℝ) :=
  (M.a*N.c-N.a*M.c)*x*x + (M.a*N.d+M.b*N.c-N.a*M.d-N.b*M.c)*x + (M.b*N.d-N.b*M.d)

private theorem cross_zero (h : M.maps x y) (g : N.maps x y) : cross M N x = 0 := by
  unfold cross
  unfold Mob.maps at h g
  linear_combination (N.c*x+N.d)*h - (M.c*x+M.d)*g

private theorem quadratic {a b c : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a*x*x+b*x+c=0) (hy : a*y*y+b*y+c=0) (hz : a*z*z+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have e : a*(x+y)+b=0 :=
    (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b)=0 by linear_combination hx-hy)).resolve_left
      (sub_ne_zero.mpr xy)
  have f : a*(x+z)+b=0 :=
    (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b)=0 by linear_combination hx-hz)).resolve_left
      (sub_ne_zero.mpr xz)
  have ha := (mul_eq_zero.mp (show a*(y-z)=0 by linear_combination e-f)).resolve_right
    (sub_ne_zero.mpr yz)
  subst a
  simp only [zero_mul,zero_add] at e hx
  exact ⟨rfl,e,by simpa [e] using hx⟩

theorem transfer {s t u : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h₁ : M.maps x s) (h₂ : M.maps y t) (h₃ : M.maps z u)
    (g₁ : N.maps x s) (g₂ : N.maps y t) (g₃ : N.maps z u)
    (nd : N.det ≠ 0) (test : N.test m = 0) : M.test m = 0 := by
  have hx := cross_zero h₁ g₁
  have hy := cross_zero h₂ g₂
  have hz := cross_zero h₃ g₃
  unfold cross at hx hy hz
  obtain ⟨e,f,g⟩ := quadratic xy xz yz hx hy hz
  let k := M.a*N.d-N.b*M.c
  have ea : N.det*M.a = k*N.a := by unfold k Mob.det; linear_combination -N.b*e
  have ec : N.det*M.c = k*N.c := by unfold k Mob.det; linear_combination -N.d*e
  have eb : N.det*M.b = k*N.b := by unfold k Mob.det; linear_combination N.a*g-N.b*f
  have ed : N.det*M.d = k*N.d := by unfold k Mob.det; linear_combination N.c*g-N.d*f
  apply mul_left_cancel₀ nd
  unfold Mob.test at test ⊢
  linear_combination m.a*eb + m.b*(ea-ed) - m.c*ec + k*test

theorem factor_line {Q : Quad} {o : Point} (q : Chart Q o)
    {s t u : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (ne : x ≠ s) :
    ∃ l, IsLine l ∧ ∀ p : Point, ∀ n : Matrix,
      (product (q.m p) n).det ≠ 0 → (product (q.m p) n).maps x s →
      (product (q.m p) n).maps y t → (product (q.m p) n).maps z u → p ∈ l := by
  by_cases h : ∃ M : Mob, M.det ≠ 0 ∧ M.maps x s ∧ M.maps y t ∧ M.maps z u
  · obtain ⟨M,hm,a,b,c⟩ := h
    obtain ⟨l,hl,hu⟩ := q.locus _ _ _ (nontrivial hm a ne)
    refine ⟨l,hl,?_⟩
    intro p n hd hx hy hz
    apply hu
    simpa only [Mob.test,neg_mul,sub_eq_add_neg] using
      transfer xy xz yz a b c hx hy hz hd (test_product _ _)
  exact ⟨linearLine 1 0 0,isLine_iff_linear.mpr ⟨1,0,0,.inl one_ne_zero,rfl⟩,
    fun _ _ hd hx hy hz => (h ⟨_,hd,hx,hy,hz⟩).elim⟩

#print axioms factor_line
end Orchard.RealRows.TheoremC.Chords
