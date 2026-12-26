import research.phase86.AnchorGauge

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point}

theorem scalar_unique {p q : Point} (F : Frame S) {a b : ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (s : Bool) (ep : F.lab p = slot s a)
    (eq : F.lab q = slot s b) (ne : p ≠ q) : a ≠ b := by
  intro e
  exact ne (F.inj hp hq (by rw [ep,eq,e]))

namespace Gauge
variable (C : Gauge S) (G : Tiny S) (x y : ℝ)

theorem ring_exists (cut : Cut S τ) (sp : Spans S) (base : C.Base G x y) :
    ∃ D : RingData S τ C.F x y,
      D.p = G.P 0 ∧ D.q = G.Q 0 ∧ D.m = G.R 0 ∧ D.lower = G.R 1 ∧ D.upper = G.R (-1) := by
  have l : Within 2 (-1) := by decide
  have r : Within 2 1 := by decide
  have o := Weave.zero 2
  obtain ⟨xl,hxl⟩ := C.coordP G x y base l
  obtain ⟨xr,hxr⟩ := C.coordP G x y base r
  obtain ⟨yl,hyl⟩ := C.coordQ G x y base l
  obtain ⟨yr,hyr⟩ := C.coordQ G x y base r
  have gl := tiny_gap G cut sp o l (by decide)
  have gr := tiny_gap G cut sp o r (by decide)
  have hx := base.2.2.1
  have hy := base.2.2.2
  let fx : Fan S τ C.F true x (G.Q 0) (G.P 0) :=
    ⟨tiny_Q G o,mem_erase.mpr ⟨G.pq o o,tiny_P G o⟩,hx,
      G.P (-1),G.P 1,xl,xr,mem_erase.mpr ⟨G.pq l o,tiny_P G l⟩,
      mem_erase.mpr ⟨G.pq r o,tiny_P G r⟩,hxl,hxr,
      scalar_unique C.F (tiny_P G l) (tiny_P G r) true hxl hxr (G.pn l r (by decide)),
      gl.1,gr.1⟩
  let fy : Fan S τ C.F false y (G.P 0) (G.Q 0) :=
    ⟨tiny_P G o,mem_erase.mpr ⟨(G.pq o o).symm,tiny_Q G o⟩,hy,
      G.Q (-1),G.Q 1,yl,yr,mem_erase.mpr ⟨(G.pq o l).symm,tiny_Q G l⟩,
      mem_erase.mpr ⟨(G.pq o r).symm,tiny_Q G r⟩,hyl,hyr,
      scalar_unique C.F (tiny_Q G l) (tiny_Q G r) false hyl hyr (G.qn l r (by decide)),
      gl.2.1,gr.2.1⟩
  exact ⟨⟨_,_,fx,fy,G.R 0,G.R 1,G.R (-1),tiny_R G o,tiny_R G r,tiny_R G l,
    C.col (reg0 G) hx hy,C.col (G.cell r l o (by decide)) hxr hyl,
    C.col (G.cell l o r (by decide)) hxl hy,C.col (G.cell o l r (by decide)) hx hyl,
    C.col (G.cell r o l (by decide)) hxr hy,C.col (G.cell o r l (by decide)) hx hyr⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem normalize_germ {D : RingData S τ C.F x y} (base : C.Base G x y)
    (hm : D.m = G.R 0) (hl : D.lower = G.R 1) (germ : D.hasOrbit) :
    ∃ d, (d=1 ∨ d= -1) ∧ C.Standard G x y d := by
  have m := hm ▸ germ.1
  have pair : C.F.lab (G.R 1) = APGeo.diag (x+y-1) ∨
      C.F.lab (G.R 1) = APGeo.diag (x+y+1) := by
    rw [← hl]
    exact germ.2.imp And.left And.left
  have p : G.R 0 ∈ C.R := C.onR _ (tiny_R G (Weave.zero _)) _ m
  have q : G.R 1 ∈ C.R := by
    rcases pair with l|l <;> exact C.onR _ (tiny_R G (by decide)) _ l
  have ne := G.rn (i:=0) (j:=1) (by decide) (by decide) (by decide)
  have ar : G.axisR = C.R := (line_unique G.r.1 (G.r.2.2 _ (by decide))
    (G.r.2.2 _ (by decide)) ne).trans (line_unique C.hr p q ne).symm
  obtain ⟨d,_,h⟩ := C.arithmetic G x y base ar
  refine ⟨d,?_,h⟩
  have hd := (h.2.2.2 1 (by decide)).2.2
  rcases pair with he|he
  · left
    have k := congrArg Label.c (hd.symm.trans he)
    simp [APGeo.diag] at k
    linarith
  · right
    have k := congrArg Label.c (hd.symm.trans he)
    simp [APGeo.diag] at k
    linarith

def Full (V₀ : Finset (Set Point)) : Prop := ∃ G : Tiny S, C.Unit G x y V₀
def Both (V₀ : Finset (Set Point)) : Prop := ∃ G : Tiny S, Original S V₀ G ∧ C.Base G x y

theorem full_both (h : C.Full x y V₀) : C.Both x y V₀ := by
  obtain ⟨G,hg,d,_,hd⟩ := h
  exact ⟨G,hg,C.original_base G x y hd⟩

theorem measured_both (tile : Tiled S V₀) (axes : HasAxes S V₀ A)
    (good : V₀ ⊆ tripleLines S) (hp : p ∈ S) (hq : q ∈ S)
    (ep : C.F.lab p = vert x) (eq : C.F.lab q = horiz y)
    (hv : line p q ∈ V₀) (aq : A p q = C.Q) (ap : A q p = C.P) :
    C.Both x y V₀ := by
  have ne : p ≠ q := fun e => slot_ne true x y (ep.symm.trans ((congrArg C.F.lab e).trans eq))
  obtain ⟨r,h⟩ := Regular.third hp hq ne (mem_tripleLines.mp (good hv)).2
  obtain ⟨G,hp',hq',_⟩ := tiny_ordered tile h hv
  have old : Original S V₀ G := by unfold Original; rw [hp',hq']; exact hv
  obtain ⟨a,b,_⟩ := axes G old
  rw [hp',hq'] at a b
  exact ⟨G,old,a.symm.trans ap,b.symm.trans aq,hp' ▸ ep,hq' ▸ eq⟩

#print axioms ring_exists
#print axioms normalize_germ
#print axioms full_both
#print axioms measured_both
end Gauge
#print axioms scalar_unique
end
end OrchardAudit86.Anchor
