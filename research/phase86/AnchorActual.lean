import research.phase86.AnchorReady
import research.phase86.APGeoGauge

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo Hole
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}

/-- AP bound from actual radius-four triangular grids on good original
three-point lines. The AP classification uses collinearity of the three
dual addresses. No per-center coordinates or compatibility of witnesses
between lines is assumed. The very large price is an absolute constant. -/
theorem ap_actual (D : Finset (Set Point)) (cut : Cut S τ)
    (sp : Spans S) (good : V₀ ⊆ tripleLines S) (tile : Tiled S V₀)
    (sub : D ⊆ V₀)
    (occurs : ∀ l ∈ D, ∃ (H : Hex S 4) (W : Axes H),
       l = line (H.P 0) (H.Q 0) ∧
       Collinear (address τ W.X) (address τ W.Y) (address τ W.Z)) :
    D.card ≤ price (10^26) * (2*defects S + 6*(tripleLines S \ V₀).card) :=
  ap_ready D cut sp good tile sub occurs (fun G con => calibration cut G con)

#print axioms ap_actual
end
end OrchardAudit86.Anchor
