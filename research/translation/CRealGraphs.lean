import research.translation.CSlots
import research.translation.CIncidence

/-! Real supports in a bounded strip. Boundary contacts, vertical critical
points and intersections on the entire plane control comparisons. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open OrchardPlane (Form)
open ProjectiveCubic (Curve)

def Shape (f : ℝ → ℝ → ℝ) : Prop :=
  (∃ C : Curve, f = C.F.value) ∨ (∃ Q : Quad, Q.LineFree ∧ f = Q.value)

variable {f : ℝ → ℝ → ℝ} {S X : Finset Point}

theorem Shape.trace (h : Shape f) (A : Finset Point) :
    Support A (A.filter fun p => f p.1 p.2 = 0) := by
  rcases h with ⟨C,rfl⟩|⟨Q,hq,rfl⟩
  · exact Or.inl ⟨C,rfl⟩
  exact Or.inr ⟨Q,hq,rfl⟩

theorem Shape.line (h : Shape f) (l : Set Point) (hl : IsLine l) (A : Finset Point)
    (hf : ∀ p ∈ A, f p.1 p.2 = 0) (ha : ∀ p ∈ A, p ∈ l) : A.card ≤ 3 := by
  rcases h with ⟨C,rfl⟩|⟨Q,hq,rfl⟩
  · have hu : A ⊆ pointsOn (zeroSet A C.F) l :=
      fun p hp => mem_pointsOn.mpr ⟨mem_zeroSet.mpr ⟨hp,hf p hp⟩,ha p hp⟩
    exact (card_le_card hu).trans (line_bound C.noLine hl)
  exact (hq.line_le_two hl hf ha).trans (by decide)

theorem Shape.vertical (h : Shape f) (x : ℝ) (A : Finset ℝ)
    (hf : ∀ y ∈ A, f x y = 0) : A.card ≤ 3 := by
  let e := fun y : ℝ => (x,y)
  rw [← card_image_of_injective A (show Function.Injective e from
    fun _ _ eq => congrArg Prod.snd eq)]
  apply h.line (linearLine 1 0 x) (isLine_iff_linear.mpr ⟨1,0,x,.inl one_ne_zero,rfl⟩)
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact hf _ hy
  · intro p hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    simp [e]

theorem Shape.horizontal (h : Shape f) (y : ℝ) :
    ∃ A : Finset ℝ, A.card ≤ 3 ∧ ∀ x, x ∈ A ↔ f x y = 0 := by
  apply bounded_set
  intro A hf
  let e := fun x : ℝ => (x,y)
  rw [← card_image_of_injective A (show Function.Injective e from
    fun _ _ eq => congrArg Prod.fst eq)]
  apply h.line (linearLine 0 1 y) (isLine_iff_linear.mpr ⟨0,1,y,.inr one_ne_zero,rfl⟩)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact hf _ hx
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    simp [e]

def critical (g : Fibre) (p : Point) := g.f p.1 p.2 = 0 ∧ g.sec p.1 p.2 p.2 = 0

structure Graph extends Fibre where
  shape : Shape f
  few : ∀ A : Finset Point, (∀ p ∈ A, critical toFibre p) → A.card ≤ 6

def slope (F : Form ℝ) (x y z : ℝ) :=
  ((F.c21*x + F.c11)*x + F.c01) + (F.c12*x+F.c02)*(y+z) + F.c03*(y*y+y*z+z*z)

def dy (F : Form ℝ) : Quad := ⟨F.c21,2*F.c12,3*F.c03,F.c11,2*F.c02,F.c01⟩

private theorem slope_diag (F : Form ℝ) (x y : ℝ) :
    slope F x y y = (dy F).value x y := by
  unfold slope dy Quad.value
  dsimp only
  ring

private theorem slope_diff (F : Form ℝ) (x y z : ℝ) :
    F.value x y - F.value x z = (y-z) * slope F x y z := by
  unfold Form.value slope
  ring

def cubicFibre (C : Curve) : Fibre where
  f := C.F.value
  sec := slope C.F
  cont := by unfold Form.value; fun_prop
  smooth := by unfold slope; fun_prop
  diff := slope_diff _
  bound := Shape.vertical (.inl ⟨C,rfl⟩)

def cubicGraph (C : Curve) : Graph where
  toFibre := cubicFibre C
  shape := .inl ⟨C,rfl⟩
  few := by
    intro A ha
    by_cases hn : ∃ x y, (dy C.F).value x y ≠ 0
    · apply Quad.six C.full C.noLine hn
      intro p hp
      rw [← slope_diag]
      exact ha p hp
    push Not at hn
    by_contra! bad
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
    have hz : C.F.value p.1 p.2 = 0 := (ha p hp).1
    obtain ⟨s,hs⟩ := C.noLine p.1 p.2 0 1 (.inr one_ne_zero)
    rw [zero_mul,add_zero,one_mul] at hs
    apply hs
    let y := p.2+s
    have e : slope C.F p.1 y p.2 = 0 := by
      have h1 := hn p.1 y
      have h2 := hn p.1 p.2
      have h3 := hn p.1 ((y+p.2)/2)
      simp only [dy,Quad.value] at h1 h2 h3
      unfold slope
      linear_combination h1/6 + h2/6 + 2*h3/3
    have he := slope_diff C.F p.1 y p.2
    rw [hz,e,mul_zero,sub_zero] at he
    exact he

def conicFibre (Q : Quad) (hq : Q.LineFree) : Fibre where
  f := Q.value
  sec x y z := Q.c11*x + Q.c02*(y+z) + Q.c01
  cont := by unfold Quad.value; fun_prop
  smooth := by fun_prop
  diff := by intros; unfold Quad.value; ring
  bound := Shape.vertical (.inr ⟨Q,hq,rfl⟩)

def conicGraph (Q : Quad) (hq : Q.LineFree) : Graph where
  toFibre := conicFibre Q hq
  shape := .inr ⟨Q,hq,rfl⟩
  few := by
    intro A ha
    have onQ : ∀ p ∈ A, Q.On p := fun p hp => (ha p hp).1
    have onL (p) (hp : p ∈ A) : Q.c11*p.1+Q.c02*(p.2+p.2)+Q.c01=0 := (ha p hp).2
    by_cases h : Q.c11 ≠ 0 ∨ 2*Q.c02 ≠ 0
    · apply le_trans _ (by decide : 2 ≤ 6)
      apply hq.line_le_two (isLine_iff_linear.mpr ⟨_,_,-Q.c01,h,rfl⟩) onQ
      intro p hp
      rw [mem_linearLine]
      linarith [onL p hp]
    push Not at h
    by_contra! bad
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
    have h2 : Q.c02 = 0 := by linarith [h.2]
    have h1 := onL p hp
    simp only [h.1,h2,zero_mul,zero_add] at h1
    obtain ⟨s,hs⟩ := hq p.1 p.2 0 1 (.inr one_ne_zero)
    have e := onQ p hp
    simp only [Quad.On,Quad.value,h.1,h2,h1,zero_mul,add_zero] at hs e
    exact hs e

def Realizes (S X : Finset Point) (g : Graph) :=
  X = S.filter fun p => g.f p.1 p.2 = 0

theorem realize (h : Support S X) : ∃ g : Graph, Realizes S X g := by
  rcases h with ⟨C,rfl⟩|⟨Q,hq,rfl⟩
  · exact ⟨cubicGraph C,rfl⟩
  · exact ⟨conicGraph Q hq,rfl⟩

theorem Graph.exceptions (g : Graph) (a b : ℝ) : ∃ E : Finset ℝ, E.card ≤ 12 ∧
    ∀ x ∉ E, g.toFibre.Safe a b x := by
  obtain ⟨L,hl,hL⟩ := g.shape.horizontal a
  obtain ⟨R,hr,hR⟩ := g.shape.horizontal b
  obtain ⟨P,hp,hP⟩ := bounded_set _ _ g.few
  let D := P.image Prod.fst
  have hd : D.card ≤ 6 := card_image_le.trans hp
  refine ⟨L ∪ R ∪ D,?_,?_⟩
  · have := card_union_le L R
    have := card_union_le (L ∪ R) D
    omega
  intro x hx
  refine ⟨fun e => hx (mem_union_left _ (mem_union_left _ ((hL x).mpr e))),
    fun e => hx (mem_union_left _ (mem_union_right _ ((hR x).mpr e))),?_⟩
  intro y hy h
  exact hx (mem_union_right _ (mem_image.mpr ⟨(x,y),(hP _).mpr
    ⟨(g.toFibre.mem.mp hy).2,h⟩,rfl⟩))

theorem common {Y : Finset Point} {g h : Graph} (hg : Realizes S X g) (hh : Realizes S Y h)
    (ne : X ≠ Y) : ∃ E : Finset ℝ, E.card ≤ 9 ∧ ∀ x ∉ E, ∀ y, g.f x y = 0 → h.f x y ≠ 0 := by
  have bd (A : Finset Point) (ha : ∀ p ∈ A, g.f p.1 p.2 = 0 ∧ h.f p.1 p.2 = 0) :
      A.card ≤ 9 := by
    let U := A ∪ S
    let L := U.filter fun p => g.f p.1 p.2 = 0
    let R := U.filter fun p => h.f p.1 p.2 = 0
    have diff : L ≠ R := by
      intro e
      apply ne
      ext p
      rw [hg,hh,mem_filter,mem_filter]
      have he : p ∈ L ↔ p ∈ R := by rw [e]
      simp only [L,R,U,mem_filter,mem_union] at he
      tauto
    have sub : A ⊆ L ∩ R := by
      intro p hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hp,(ha _ hp).1⟩,
        mem_filter.mpr ⟨mem_union_left _ hp,(ha _ hp).2⟩⟩
    exact (card_le_card sub).trans ((g.shape.trace U).nine (h.shape.trace U) diff)
  obtain ⟨P,hp,hP⟩ := bounded_set _ _ bd
  refine ⟨P.image Prod.fst,card_image_le.trans hp,?_⟩
  intro x hx y h1 h2
  exact hx (mem_image.mpr ⟨(x,y),(hP _).mpr ⟨h1,h2⟩,rfl⟩)

theorem comparison {Y : Finset Point} {g h : Graph} (hg : Realizes S X g) (hh : Realizes S Y h)
    (same : X = Y → g = h) (a b : ℝ) (k j : ℕ) (p : Prop) :
    ∃ E : Finset ℝ, E.card ≤ 33 ∧ ∀ l r : ℝ, l ≤ r →
      (∀ t ∈ Set.Icc l r, t ∉ E) →
      (Fibre.ahead g.toFibre h.toFibre a b k j p l ↔
       Fibre.ahead g.toFibre h.toFibre a b k j p r) := by
  obtain ⟨L,hl,hL⟩ := g.exceptions a b
  obtain ⟨R,hr,hR⟩ := h.exceptions a b
  have aux : ∃ E : Finset ℝ, E.card ≤ 9 ∧
      ∀ x ∉ E, g.toFibre = h.toFibre ∨ ∀ y, g.f x y = 0 → h.f x y ≠ 0 := by
    by_cases e : X = Y
    · exact ⟨∅,by simp,fun _ _ => .inl (congrArg Graph.toFibre (same e))⟩
    obtain ⟨E,he,hE⟩ := common hg hh e
    exact ⟨E,he,fun x hx => .inr (hE x hx)⟩
  obtain ⟨E,he,hE⟩ := aux
  refine ⟨L ∪ R ∪ E,?_,?_⟩
  · have := card_union_le L R
    have := card_union_le (L ∪ R) E
    omega
  intro l r e hem
  apply Fibre.compare_interval e
  intro t ht
  have ha := hem t ht
  simp only [mem_union,not_or] at ha
  exact ⟨hL _ ha.1.1,hR _ ha.1.2,hE _ ha.2⟩

#print axioms comparison

end Orchard.RealRows.TheoremC
