import research.phase86.AnchorRotate

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo Hole
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q z : Point}

namespace Atlas
variable (E : Atlas S) (r : Rot) {u : Pt}

def sample (e : Point × Point) : Pt :=
  place r ⌊-((E.C r).F.lab e.1).c⌋ ⌊-((E.C r).F.lab e.2).c⌋

def testable (V₀ : Finset (Set Point)) :=
  ((S ×ˢ S).image (E.sample r)).filter fun u =>
    (E.C r).Both (xval r u) (yval r u) V₀

theorem pair_sample (h : E.pair u r p q) : E.sample r (p,q) = u := by
  unfold sample
  simp only [h.2.2.1,h.2.2.2,vert,horiz,neg_neg,xval,yval,Int.floor_intCast]
  have key := decode_key (r,true) u
  exact key

theorem mem_testable : u ∈ E.testable r V₀ ↔ (E.C r).Both (xval r u) (yval r u) V₀ := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨G,_,base⟩ := h
  have a := (reg0 G).p_mem
  have b := (reg0 G).q_mem
  exact mem_image.mpr ⟨(G.P 0,G.Q 0),mem_product.mpr ⟨a,b⟩,
    E.pair_sample r ⟨a,b,base.2.2⟩⟩

def present (V₀ : Finset (Set Point)) :=
  (E.testable .xy V₀).filter fun u => (E.C .xy).Full (xval .xy u) (yval .xy u) V₀

theorem mem_present : u ∈ E.present V₀ ↔ (E.C r).Full (xval r u) (yval r u) V₀ := by
  constructor
  · exact fun h => E.full_all u .xy r (mem_filter.mp h).2
  · intro h
    have f := E.full_all u r .xy h
    exact mem_filter.mpr ⟨(E.mem_testable .xy).mpr ((E.C .xy).full_both _ _ f),f⟩

theorem chart_exists (cut : Cut S τ) (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (tile : Tiled S V₀) (axes : HasAxes S V₀ A) :
    ∃ C : RealChart S V₀ τ A (E.present V₀) E.carrier (E.blocked V₀ A) r, C.F = (E.C r).F := by
  let J := E.testable r V₀
  have exists_ring (u : Pt) (hu : u ∈ J) :=
    (E.C r).measured_ring _ _ cut sp axes ((E.mem_testable r).mp hu)
  choose ring htrue hQ hP hgerm using exists_ring
  have pair (u : Pt) (hu : u ∈ J) : E.pair u r (ring u hu).p (ring u hu).q :=
    ⟨(ring u hu).fy.hp,(ring u hu).fx.hp,(ring u hu).fx.eq,(ring u hu).fy.eq⟩
  refine ⟨{
    F := (E.C r).F
    axis := fun s => if s then (E.C r).P else (E.C r).Q
    axis_line := ?_
    on_axis := ?_
    eligible := J
    ringAt := ring
    column := fun u hu => E.at_pair u r (pair u hu)
    genuine := fun u hu => by rw [E.at_pair u r (pair u hu)]; exact htrue u hu
    selects := fun u hu => ⟨hQ u hu,hP u hu⟩
    complete := ?_
    group := ?_
    blocking := fun u p q hp hq ep eq => E.block_test u r ⟨hp,hq,ep,eq⟩ A V₀
  },rfl⟩
  · intro s
    cases s
    · exact (E.C r).hq
    · exact (E.C r).hp
  · intro s t p hp ep
    cases s
    · exact (E.C r).onQ p hp t ep
    · exact (E.C r).onP p hp t ep
  · intro u p q hp hq ep eq hv h₁ h₂
    exact (E.mem_testable r).mpr
      ((E.C r).measured_both _ _ tile axes good hp hq ep eq hv h₁ h₂)
  · intro u
    rw [E.mem_present r]
    constructor
    · intro h
      have test := (E.mem_testable r).mpr ((E.C r).full_both _ _ h)
      exact ⟨test,(hgerm _ test).mpr h⟩
    · rintro ⟨m,h⟩
      exact (hgerm _ m).mp h

theorem ring_two (cut : Cut S τ) (sp : Spans S)
    (C : RealChart S V₀ τ A (E.present V₀) E.carrier (E.blocked V₀ A) r)
    (h : C.F = (E.C r).F) : SecondRing C := by
  intro u hu v hv
  rw [h]
  have he : xval r v + yval r v = xval r u + yval r u := by
    unfold xval yval
    exact_mod_cast hv.1
  have side : xval r v = xval r u+1 ∨ xval r v = xval r u-1 := by
    unfold xval
    exact_mod_cast hv.2
  exact (E.C r).second_data _ _ cut sp ((E.mem_present r).mp hu) _ _ he side

theorem faithful (C : Charts S V₀ τ A (E.present V₀) E.carrier (E.blocked V₀ A))
    (e : ∀ r, (C r).F = (E.C r).F) : Faithful C := by
  unfold Faithful
  rw [e,e]
  refine ⟨(E.C .xy).reads,?_⟩
  intro q hq i h
  have a := (E.C .yz).reads false q hq i h
  have b := (E.next .yz).y q hq _ a
  exact (E.next .zx).x q hq _ b

theorem aligned (C : Charts S V₀ τ A (E.present V₀) E.carrier (E.blocked V₀ A))
    (e : ∀ r, (C r).F = (E.C r).F) : Aligned C := by
  intro u hu
  obtain ⟨G,_,d,_,st⟩ := (E.mem_present .xy).mp hu
  obtain ⟨a,b,c⟩ := st.2.2.2 0 (by decide)
  simp only [Int.cast_zero,mul_zero,add_zero,sub_zero] at a b c
  have hx := (reg0 G).p_mem
  have hy := (reg0 G).q_mem
  have hz := (reg0 G).r_mem
  have yp := (E.next .xy).y _ hy _ b
  have zq := (E.next .xy).z _ hz _ c
  have zp := (E.next .yz).y _ hz _ zq
  have xm := (E.next .xy).x _ hx _ a
  have xq := (E.next .yz).z _ hx _ xm
  refine ⟨G.P 0,hx,G.Q 0,hy,G.R 0,hz,?_,?_,?_⟩
  · change (C .xy).F.lab (G.P 0) = vert _ ∧ (C .xy).F.lab (G.Q 0) = horiz _
    rw [e];exact ⟨a,b⟩
  · change (C .yz).F.lab (G.Q 0) = vert (xval .yz u) ∧
      (C .yz).F.lab (G.R 0) = horiz (yval .yz u)
    rw [e,show yval .yz u = -(xval .xy u+yval .xy u) from (rot_next .xy u).2]
    exact ⟨yp,zq⟩
  · change (C .zx).F.lab (G.R 0) = vert (yval .yz u) ∧
      (C .zx).F.lab (G.P 0) = horiz (xval .xy u)
    rw [e,show yval .yz u = -(xval .xy u+yval .xy u) from (rot_next .xy u).2]
    rw [neg_neg] at xq
    exact ⟨zp,xq⟩

theorem realized (cut : Cut S τ) (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (tile : Tiled S V₀) (axes : HasAxes S V₀ A)
    {l : Set Point} (h : l ∈ (E.present V₀).image E.carrier) :
    AtLine S V₀ τ A l := by
  choose C e using fun r => E.chart_exists r cut sp good tile axes
  exact ⟨_,_,_,h,C,E.aligned C e,E.faithful C e,fun r => E.ring_two r cut sp (C r) (e r)⟩

#print axioms pair_sample
#print axioms mem_testable
#print axioms mem_present
#print axioms chart_exists
#print axioms ring_two
#print axioms faithful
#print axioms aligned
#print axioms realized
end Atlas
end
end OrchardAudit86.Anchor
