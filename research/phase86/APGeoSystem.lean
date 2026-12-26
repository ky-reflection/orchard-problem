import research.phase86.APGeoObserve
import research.phase86.AnchorIdentity
/-! One cyclic coordinate chart of a physical AP group. The inputs are
measurements on the original finite point set, before any selection of
boxes or target classes. -/
open Orchard Finset
namespace OrchardAudit86.APGeo
open Hole Anchor PoleStep
open scoped Classical
noncomputable section

structure RealChart (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (T : Finset Pt)
    (center : Pt → Set Point) (blocked : View → Pt → Prop) (r : Rot) where
  F : Frame S
  axis : Bool → Set Point
  axis_line : ∀ s, IsLine (axis s)
  on_axis : ∀ {s t q}, q ∈ S → F.lab q = slot s t → q ∈ axis s
  eligible : Finset Pt
  ringAt : ∀ u ∈ eligible, RingData S τ F (xval r u) (yval r u)
  column : ∀ u (h : u ∈ eligible),
    center u = line (ringAt u h).p (ringAt u h).q
  genuine : ∀ u ∈ eligible, center u ∈ V
  selects : ∀ u (h : u ∈ eligible),
    A (ringAt u h).p (ringAt u h).q = axis false ∧
    A (ringAt u h).q (ringAt u h).p = axis true
  /-- Every good triple using both old physical axes has an observed ring. -/
  complete : ∀ u p q, p ∈ S → q ∈ S → F.lab p = vert (xval r u) →
    F.lab q = horiz (yval r u) → line p q ∈ V →
    A p q = axis false → A q p = axis true → u ∈ eligible
  /-- This is the definition of the group fiber among the measured rings. -/
  group : ∀ u, u ∈ T ↔ ∃ h : u ∈ eligible, (ringAt u h).hasOrbit
  /-- The two orientation predicates simply read the physical axis
  assigned to the partner, or a column outside V. -/
  blocking : ∀ u p q, p ∈ S → q ∈ S → F.lab p = vert (xval r u) →
    F.lab q = horiz (yval r u) →
    (blocked (r,true) u ↔ (line p q ∈ V → A p q ≠ axis false)) ∧
    (blocked (r,false) u ↔ (line p q ∈ V → A q p ≠ axis true))

variable {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop} {r : Rot}

theorem swap_line {p q : Point} (hne : p ≠ q) : line q p = line p q :=
  line_unique ⟨q,p,hne.symm,rfl⟩ (right_mem_line _ _) (left_mem_line _ _) hne

namespace RealChart
variable (C : RealChart S V τ A T center blocked r)

def chart (cut : Cut S τ) (good : V ⊆ tripleLines S) : APGeo.Chart T blocked r where
  S := C.F.labels
  normal := C.F.norm
  eligible := C.eligible
  patch := fun u h => (C.ringAt u h).patch cut
  true_patch := by
    intro u h
    apply RingData.true_patch
    rw [← C.column u h]
    exact good (C.genuine _ h)
  measured := by
    intro u hp hq hx hy
    obtain ⟨p,hp,ep⟩ := mem_image.mp hp
    obtain ⟨q,hq,eq⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂⟩ := C.blocking u p q hp hq ep eq
    rw [h₁] at hx
    rw [h₂] at hy
    push Not at hx hy
    exact C.complete u p q hp hq ep eq hx.1 hx.2 hy.2
  group := C.group

theorem locate {u : Pt} (h : u ∈ T) (s : Bool) :
    ∃ p ∈ S, ∃ q ∈ S.erase p, C.F.lab p = slot s (anchor (r,s) u) ∧
      C.F.lab q = slot (!s) (indexAt (r,s) u) ∧
      center u = line p q ∧ A p q = C.axis (!s) ∧
      Nonempty (Fan S τ C.F (!s) (indexAt (r,s) u) p q) := by
  obtain ⟨hu,_⟩ := (C.group u).mp h
  have he := C.column u hu
  have ha := C.selects u hu
  let P := C.ringAt u hu
  cases s
  · exact ⟨P.q,P.fx.hp,P.p,P.fx.hq,P.fy.eq,P.fx.eq,
      he.trans (swap_line (mem_erase.mp P.fx.hq).1).symm,ha.2,⟨P.fx⟩⟩
  · exact ⟨P.p,P.fy.hp,P.q,P.fy.hq,P.fx.eq,P.fy.eq,he,ha.1,⟨P.fy⟩⟩

theorem read_neighbors (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {u : Pt} (h : u ∈ T) (s : Bool) {p q : Point}
    (ep : C.F.lab p = slot s (anchor (r,s) u))
    (f : Fan S τ C.F (!s) (indexAt (r,s) u) p q) :
    ∃ l ∈ S.erase p, ∃ z ∈ S.erase p, l ≠ z ∧ q ≠ l ∧ q ≠ z ∧
      C.F.lab l = slot (!s) ((indexAt (r,s) u:ℝ)-1) ∧
      C.F.lab z = slot (!s) ((indexAt (r,s) u:ℝ)+1) ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p l) ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p z) := by
  have hu := (C.chart cut good).units_at h
  refine f.neighbors (b := (anchor (r,s) u:ℝ)) cut (by simpa using ep) ?_
  cases s
  · exact hu.1
  · exact hu.2

theorem old_partner {u : Pt} (s : Bool) {p q : Point}
    (hp : p ∈ S) (hq : q ∈ S.erase p)
    (ep : C.F.lab p = slot s (anchor (r,s) u))
    (eq : C.F.lab q = slot (!s) (indexAt (r,s) u))
    (hb : blocked (r,s) u) :
    line p q ∈ V → A p q ≠ C.axis (!s) := by
  cases s
  · have h := (C.blocking u q p (mem_erase.mp hq).2 hp eq ep).2.mp hb
    rwa [swap_line (mem_erase.mp hq).1.symm] at h
  · exact (C.blocking u p q hp (mem_erase.mp hq).2 ep eq).1.mp hb

end RealChart

#print axioms swap_line
#print axioms RealChart.chart
#print axioms RealChart.locate
#print axioms RealChart.read_neighbors
#print axioms RealChart.old_partner
end
end OrchardAudit86.APGeo
