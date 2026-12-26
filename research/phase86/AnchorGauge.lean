import research.phase86.AnchorSmall

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point}

/-- A projective basis with the three concurrent axes in standard position.
These are frame laws for the original point set, with no assumptions on
which eligible centers are present, or any matching of their signs. -/
structure Gauge (S : Finset Point) where
  F : Frame S
  P : Set Point
  Q : Set Point
  R : Set Point
  hp : IsLine P
  hq : IsLine Q
  hr : IsLine R
  onP : ∀ p ∈ S, ∀ t, F.lab p = vert t → p ∈ P
  onQ : ∀ p ∈ S, ∀ t, F.lab p = horiz t → p ∈ Q
  onR : ∀ p ∈ S, ∀ t, F.lab p = APGeo.diag t → p ∈ R
  offP : ∀ p ∈ S, p ∈ P → p ∉ Q → ∃ t, F.lab p = vert t
  offQ : ∀ p ∈ S, p ∈ Q → p ∉ P → ∃ t, F.lab p = horiz t
  offR : ∀ p ∈ S, p ∈ R → p ∉ P → ∃ t, F.lab p = APGeo.diag t
  col : ∀ {p q r x y}, Regular S p q r → F.lab p = vert x → F.lab q = horiz y →
    hits (F.lab r) x y
  reads : ∀ s, Reads F s

namespace Gauge
variable (C : Gauge S) (G : Tiny S) (x y : ℝ)

def Base : Prop :=
  G.axisP = C.P ∧ G.axisQ = C.Q ∧ C.F.lab (G.P 0) = vert x ∧ C.F.lab (G.Q 0) = horiz y

def Standard (d : ℝ) : Prop :=
  G.axisP = C.P ∧ G.axisQ = C.Q ∧ G.axisR = C.R ∧
  ∀ i, Within 2 i →
    C.F.lab (G.P i) = vert (x+d*i) ∧
    C.F.lab (G.Q i) = horiz (y+d*i) ∧
    C.F.lab (G.R i) = APGeo.diag (x+y-d*i)

def Unit (V₀ : Finset (Set Point)) : Prop :=
  Original S V₀ G ∧ ∃ d, (d=1 ∨ d= -1) ∧ C.Standard G x y d

theorem original_base {d : ℝ} (h : C.Standard G x y d) : C.Base G x y := by
  obtain ⟨a,b,_⟩ := h.2.2.2 0 (Weave.zero _)
  exact ⟨h.1,h.2.1,by simpa using a,by simpa using b⟩

theorem coordP (base : C.Base G x y) {i : ℤ} (hi : Within 2 i) :
    ∃ t, C.F.lab (G.P i) = vert t :=
  C.offP _ (tiny_P G hi) (base.1 ▸ G.p.2.2 i hi) (base.2.1 ▸ (G.axes.p_off hi).1)

theorem coordQ (base : C.Base G x y) {i : ℤ} (hi : Within 2 i) :
    ∃ t, C.F.lab (G.Q i) = horiz t :=
  C.offQ _ (tiny_Q G hi) (base.2.1 ▸ G.q.2.2 i hi) (base.1 ▸ (G.axes.q_off hi).1)

theorem coordR (base : C.Base G x y) (ar : G.axisR = C.R) {i : ℤ} (hi : Within 2 i) :
    ∃ t, C.F.lab (G.R i) = APGeo.diag t := by
  have off := (G.axes.r_off (i := -i) (by omega)).1
  change G.R (- -i) ∉ G.axisP at off
  rw [neg_neg] at off
  exact C.offR _ (tiny_R G hi) (ar ▸ G.r.2.2 i hi) (base.1 ▸ off)

theorem arithmetic (base : C.Base G x y) (ar : G.axisR = C.R) :
    ∃ d, d ≠ 0 ∧ C.Standard G x y d := by
  choose! a ha using fun i hi => C.coordP G x y base (i:=i) hi
  choose! b hb using fun i hi => C.coordQ G x y base (i:=i) hi
  choose! c hc using fun i hi => C.coordR G x y base ar (i:=i) hi
  have sum (i j : ℤ) (hi : Within 2 i) (hj : Within 2 j) (hk : Within 2 (-i-j)) :
      a i + b j = c (-i-j) := by
    have h := C.col (G.cell hi hj hk (by omega)) (ha i hi) (hb j hj)
    rw [hc _ hk] at h
    simp only [hits,APGeo.diag] at h
    linarith
  have ax : a 0 = x := slot_equal (s:=true) ((ha 0 (Weave.zero _)).symm.trans base.2.2.1)
  have by₀ : b 0 = y := slot_equal (s:=false) ((hb 0 (Weave.zero _)).symm.trans base.2.2.2)
  let d := a 1-x
  have d0 : d ≠ 0 := by
    intro e
    have e' := sub_eq_zero.mp e
    exact G.pn (i:=1) (j:=0) (by decide) (by decide) (by decide)
      (C.F.inj (tiny_P G (by decide)) (tiny_P G (by decide))
        ((ha 1 (by decide)).trans (by rw [e',base.2.2.1])))
  have step (j : ℤ) (hj : Within 2 j) (hi : Within 2 (j+1)) :
      b (j+1) = b j + d := by
    have g := sum 1 j (by decide) hj (by omega)
    have h := sum 0 (j+1) (by decide) hi (by omega)
    rw [show -(0:ℤ)-(j+1) = -1-j by omega] at h
    unfold d
    linarith
  have eb (i : ℤ) (hi : Within 2 i) : b i = y+d*i := by
    refine along_interval (fun j => b j = y+d*j) 2 (by simpa using by₀) ?_ _ hi
    intro j hj hk
    rw [step j hj hk]
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨d,d0,base.1,base.2.1,ar,?_⟩
  intro i hi
  have ai := sum i 0 hi (by decide) (by omega)
  have bi := sum 0 i (by decide) hi (by omega)
  have ci := sum 0 (-i) (by decide) (by omega) (by omega)
  simp only [sub_zero,neg_zero,zero_sub,neg_neg] at ai bi ci
  rw [ha _ hi,hb _ hi,hc _ hi,eb i hi]
  have e := eb (-i) (by omega)
  push_cast at e
  exact ⟨congrArg vert (by linarith [eb i hi]),rfl,congrArg APGeo.diag (by linarith)⟩

#print axioms original_base
#print axioms coordP
#print axioms coordQ
#print axioms coordR
#print axioms arithmetic
end Gauge
end
end OrchardAudit86.Anchor
