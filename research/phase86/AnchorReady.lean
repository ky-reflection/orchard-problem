import research.phase86.AnchorSamples

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo Hole
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point}

theorem from_zero (cut : Cut S τ) (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (tile : Tiled S V₀) (axes : HasAxes S V₀ A)
    {G : Tiny S} (orig : Original S V₀ G)
    {E : Atlas S} (cal : Calibrated G E) :
    AtLine S V₀ τ A (line (G.P 0) (G.Q 0)) := by
  have h := calibrated_unit cal orig
  have mg : (0:Pt) ∈ E.present V₀ := by
    apply (E.mem_present .xy).mpr
    simpa [xval,yval,coord,first,second] using h
  refine E.realized cut sp good tile axes
    (mem_image.mpr ⟨0,mg,E.at_pair 0 .xy ⟨(reg0 G).p_mem,(reg0 G).q_mem,?_,?_⟩⟩)
  · simpa [xval,first,coord] using cal.2.2.2.1
  · simpa [yval,second,coord] using cal.2.2.2.2.1

theorem ap_ready (D : Finset (Set Point)) (cut : Cut S τ)
    (sp : Spans S) (good : V₀ ⊆ tripleLines S) (tile : Tiled S V₀)
    (sub : D ⊆ V₀)
    (occurs : ∀ l ∈ D, ∃ (H : Hex S 4) (W : Axes H),
       l = line (H.P 0) (H.Q 0) ∧
       Collinear (address τ W.X) (address τ W.Y) (address τ W.Z))
    (frame : ∀ G : Tiny S,
      Collinear (address τ G.axisP) (address τ G.axisQ) (address τ G.axisR) →
        ∃ E : Atlas S, Calibrated G E) :
    D.card ≤ price (10^26) * (2*defects S + 6*(tripleLines S \ V₀).card) := by
  obtain ⟨A,m,axes⟩ := assign_small sp tile
  refine recorded_bound D (10^26) le_rfl cut good sp (by decide : 1 ≤ 2)
    (measured_trace m) ?_ sub
  intro l hl
  obtain ⟨H,W,e,con⟩ := occurs l hl
  let G : Tiny S := H.balanced W
  obtain ⟨E,hE⟩ := frame G con
  have old : Original S V₀ G := by
    change line (H.P 0) (H.Q 0) ∈ V₀
    rw [← e]; exact sub hl
  rw [e]
  exact from_zero cut sp good tile axes old hE

#print axioms from_zero
#print axioms ap_ready

end
end OrchardAudit86.Anchor
