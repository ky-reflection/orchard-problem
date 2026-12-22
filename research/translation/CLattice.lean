import research.translation.CCells

/-! Lattice points on nonlinear supports by translation. Inside a cell
choose one representative. A fixed nonzero integral displacement from it
can occur at most nine times over the whole grid. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open OrchardPlane (Form)
open ProjectiveCubic (Curve)

private def shiftF (F : Form ℝ) (a b : ℝ) : Form ℝ :=
  ⟨F.c30,F.c21,F.c12,F.c03,
   F.c20+3*F.c30*a+F.c21*b,
   F.c11+2*F.c21*a+2*F.c12*b,
   F.c02+F.c12*a+3*F.c03*b,
   F.c10+2*F.c20*a+F.c11*b+3*F.c30*a*a+2*F.c21*a*b+F.c12*b*b,
   F.c01+F.c11*a+2*F.c02*b+F.c21*a*a+2*F.c12*a*b+3*F.c03*b*b,
   F.value a b⟩

private def shiftQ (Q : Quad) (a b : ℝ) : Quad :=
  ⟨Q.c20,Q.c11,Q.c02,Q.c10+2*Q.c20*a+Q.c11*b,Q.c01+Q.c11*a+2*Q.c02*b,Q.value a b⟩

theorem Shape.shift {f : ℝ → ℝ → ℝ} (h : Shape f) (a b : ℝ) :
    Shape (fun x y => f (x+a) (y+b)) := by
  rcases h with ⟨C,rfl⟩|⟨Q,hq,rfl⟩
  · have e (x y) : (shiftF C.F a b).value x y = C.F.value (x+a) (y+b) := by
      simp only [shiftF, Form.value]
      ring
    have hl : (shiftF C.F a b).noLine := by
      intro x y u v hn
      obtain ⟨s,hs⟩ := C.noLine (x+a) (y+b) u v hn
      exact ⟨s,by rw [e,add_right_comm x,add_right_comm y]; exact hs⟩
    exact Or.inl ⟨⟨shiftF C.F a b,C.full,hl⟩,funext fun x => funext fun y => (e x y).symm⟩
  · have e (x y) : (shiftQ Q a b).value x y = Q.value (x+a) (y+b) := by
      simp only [shiftQ, Quad.value]
      ring
    have hl : (shiftQ Q a b).LineFree := by
      intro x y u v hn
      obtain ⟨s,hs⟩ := hq (x+a) (y+b) u v hn
      exact ⟨s,by rw [e,add_right_comm x,add_right_comm y]; exact hs⟩
    exact Or.inr ⟨shiftQ Q a b,hl,funext fun x => funext fun y => (e x y).symm⟩

theorem Shape.shift_nine {f : ℝ → ℝ → ℝ} (h : Shape f) (a b : ℝ) (nz : a ≠ 0 ∨ b ≠ 0)
    (A : Finset Point) (ha : ∀ p ∈ A, f p.1 p.2 = 0 ∧ f (p.1+a) (p.2+b) = 0) :
    A.card ≤ 9 := by
  by_contra! bad
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
  have move (x y) (he : f x y = 0) : f (x+a) (y+b) = 0 := by
    let U := insert (x,y) A
    let X := U.filter fun p => f p.1 p.2 = 0
    let Y := U.filter fun p => f (p.1+a) (p.2+b) = 0
    have eq : X = Y := by
      by_contra ne
      have sub : A ⊆ X ∩ Y := by
        intro z hz
        have hu : z ∈ U := mem_insert_of_mem hz
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hu,(ha z hz).1⟩,mem_filter.mpr ⟨hu,(ha z hz).2⟩⟩
      exact bad.not_ge ((card_le_card sub).trans
        ((h.trace U).nine ((h.shift a b).trace U) ne))
    have hx : (x,y) ∈ X := mem_filter.mpr ⟨mem_insert_self _ _,he⟩
    rw [eq] at hx
    exact (mem_filter.mp hx).2
  let v := fun n : ℕ => (p.1+n*a,p.2+n*b)
  have hv (n : ℕ) : f (v n).1 (v n).2 = 0 := by
    induction n with
    | zero => simpa [v] using (ha p hp).1
    | succ n => simpa [v,add_mul,add_assoc] using move _ _ ‹f (v n).1 (v n).2 = 0›
  have inj : Function.Injective v := by
    intro i j e
    apply Nat.cast_injective (R := ℝ)
    rcases nz with h|h
    · exact mul_right_cancel₀ h (add_left_cancel (congrArg Prod.fst e))
    exact mul_right_cancel₀ h (add_left_cancel (congrArg Prod.snd e))
  have hl : IsLine (linearLine b (-a) (b*p.1+(-a)*p.2)) :=
    isLine_iff_linear.mpr ⟨_,_,_,nz.symm.imp_right neg_ne_zero.mpr,rfl⟩
  have cnt := h.line _ hl ((range 4).image v) (by
    intro x hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    exact hv n) (by
    intro x hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    simp only [mem_linearLine,v]
    ring)
  rw [card_image_of_injective _ inj,card_range] at cnt
  omega

private def cuts (K L : ℕ) := (range (K/L+1)).image fun i => (((i+1)*L-1 : ℕ) : ℝ)
private def steps (L : ℕ) := (range (2*L)).image fun i : ℕ => (i:ℝ) - L

private theorem near {K L i j : ℕ} (hl : 0 < L) (hi : i < K)
    (he : ∀ x ∈ cuts K L, (i:ℝ) ≤ x → (j:ℝ) ≤ x) : j < i+L := by
  have h1 := Nat.mod_lt i hl
  have h2 := Nat.div_add_mod' i L
  have h3 : (i/L+1)*L = i/L*L+L := by ring
  have h4 : i/L < K/L+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  have h5 := he _ (mem_image_of_mem _ (mem_range.mpr h4))
    (by exact_mod_cast (show i ≤ (i/L+1)*L-1 by omega))
  have h6 : j ≤ (i/L+1)*L-1 := by exact_mod_cast h5
  omega

private theorem step_mem {K L i j : ℕ} (hl : 0 < L) (hi : i < K) (hj : j < K)
    (he : (cuts K L).filter (fun x => (i:ℝ) ≤ x) =
          (cuts K L).filter (fun x => (j:ℝ) ≤ x)) : (j:ℝ)-i ∈ steps L := by
  have h1 := near (j := j) hl hi (fun t ht e =>
    (mem_filter.mp (show t ∈ (cuts K L).filter (fun x => (j:ℝ) ≤ x) from
      he ▸ mem_filter.mpr ⟨ht,e⟩)).2)
  have h2 := near (j := i) hl hj (fun t ht e =>
    (mem_filter.mp (show t ∈ (cuts K L).filter (fun x => (i:ℝ) ≤ x) from
      he.symm ▸ mem_filter.mpr ⟨ht,e⟩)).2)
  refine mem_image.mpr ⟨j+L-i,mem_range.mpr (by omega),?_⟩
  rw [Nat.cast_sub (by omega : i ≤ j+L),Nat.cast_add]
  ring

/-- Finite lattice estimate. For K at most L³, the right hand side is
at most 99 + 60 L². No convexity or curvature hypothesis. -/
theorem Graph.lattice (g : Graph) (A : Finset Point) (K L : ℕ) (hl : 0 < L)
    (ha : ∀ p ∈ A, g.f p.1 p.2 = 0)
    (grid : ∀ p ∈ A, ∃ i j : ℕ, i < K ∧ j < K ∧ p.1 = i ∧ p.2 = j) :
    A.card ≤ 99 + 24*(K/L) + 36*L^2 := by
  let D := cuts K L
  let s := signature D
  let I := A.image s
  have hi : I.card ≤ 99 + 24*(K/L) := by
    have hd : D.card ≤ K/L+1 := card_image_le.trans (card_range _).le
    have h := g.cells D A ha
    change I.card ≤ 75 + 24*D.card at h
    omega
  have rep (t) (ht : t ∈ I) : ∃ p ∈ A, s p = t := mem_image.mp ht
  have reps (t) : ∃ p : Point, t ∈ I → p ∈ A ∧ s p = t := by
    by_cases h : t ∈ I
    · obtain ⟨p,hp,e⟩ := rep t h
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    exact ⟨(0,0),fun e => (h e).elim⟩
  choose f hf using reps
  let B := I.image f
  let V := (steps L ×ˢ steps L).erase (0,0)
  let U := fun v : Point => A.filter fun p => g.f (p.1+v.1) (p.2+v.2) = 0
  have sub : A ⊆ B ∪ V.biUnion U := by
    intro p hp
    have ht : s p ∈ I := mem_image_of_mem _ hp
    let r := f (s p)
    obtain ⟨hr,he⟩ := hf _ ht
    change r ∈ A at hr
    change s r = s p at he
    by_cases e : r = p
    · exact mem_union_left _ (show p ∈ B from mem_image.mpr ⟨_,ht,e⟩)
    have hx := congrArg Prod.fst he.symm
    have hy := congrArg Prod.snd he.symm
    simp only [s,signature,D] at hx hy
    obtain ⟨i,j,hi,hj,px,py⟩ := grid p hp
    obtain ⟨k,l,hk,hl',rx,ry⟩ := grid r hr
    rw [px,rx] at hx
    rw [py,ry] at hy
    have hv : (r.1-p.1,r.2-p.2) ∈ V := by
      apply mem_erase.mpr
      constructor
      · intro eq
        exact e (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst eq))
          (sub_eq_zero.mp (congrArg Prod.snd eq)))
      rw [px,py,rx,ry]
      exact mem_product.mpr ⟨step_mem hl hi hk hx,step_mem hl hj hl' hy⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hp,?_⟩⟩)
    simpa only [add_sub_cancel] using ha r hr
  have bound (v) (hv : v ∈ V) : (U v).card ≤ 9 := by
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      exact (mem_erase.mp hv).1 (Prod.ext h.1 h.2)
    exact g.shape.shift_nine _ _ nz _ fun p hp =>
      ⟨ha p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hv : V.card ≤ (2*L)*(2*L) := by
    apply (card_le_card (erase_subset _ _)).trans
    rw [card_product]
    have h : (steps L).card ≤ 2*L := card_image_le.trans (card_range _).le
    exact Nat.mul_le_mul h h
  have hU : (V.biUnion U).card ≤ V.card * 9 :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ bound)
  have hb : B.card ≤ I.card := card_image_le
  have hc := (card_le_card sub).trans (card_union_le _ _)
  nlinarith only [hi,hc,hb,hU,hv]

#print axioms Shape.shift_nine
#print axioms Graph.lattice


/-- Integer form of the uniform O(K^(2/3)) bound, valid for every subset
of a real line-free cubic or conic in the given lattice chart. -/
theorem Support.lattice {S X A : Finset Point} (h : Support S X) (sub : A ⊆ X)
    (K : ℕ) (hK : 0 < K)
    (grid : ∀ p ∈ A, ∃ i j : ℕ, i < K ∧ j < K ∧ p.1 = i ∧ p.2 = j) :
    A.card ^ 3 ≤ 257259456 * K ^ 2 := by
  obtain ⟨g,hg⟩ := realize h
  have onG (p) (hp : p ∈ A) : g.f p.1 p.2 = 0 := by
    have h := sub hp
    unfold Realizes at hg
    rw [hg] at h
    exact (mem_filter.mp h).2
  have ex : ∃ n : ℕ, K ≤ n^3 := ⟨K,Nat.le_self_pow (by decide) K⟩
  let L := Nat.find ex
  have e : K ≤ L^3 := Nat.find_spec ex
  have hl : 0 < L := Nat.pos_of_ne_zero fun he => by rw [he] at e; simp at e; omega
  have u : L^3 ≤ 8*K := by
    by_cases low : L = 1
    · rw [low,one_pow]
      omega
    have ha : (L-1)^3 < K := lt_of_not_ge (Nat.find_min ex (show L-1 < L by omega))
    have := Nat.pow_le_pow_left (show L ≤ 2*(L-1) by omega) 3
    rw [mul_pow] at this
    omega
  have d : K/L ≤ L^2 := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [← pow_succ]
    exact (Nat.div_mul_le_self _ _).trans e
  have b := g.lattice A K L hl onG grid
  have pos : 1 ≤ L^2 := Nat.one_le_pow _ _ hl
  have ub := Nat.pow_le_pow_left (show A.card ≤ 159 * L^2 by omega) 3
  rw [mul_pow,← pow_mul,show 2*3 = 3*2 by decide,pow_mul] at ub
  exact ub.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)).trans
    (by rw [mul_pow,← mul_assoc]; exact le_rfl))

#print axioms Support.lattice

end Orchard.RealRows.TheoremC
