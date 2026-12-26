import research.phase86.APGeoPatch
import research.phase86.HoleBatch

/-! A real dual-chart realization of the two-axis rule in §2.2.
The same group is read in three cyclic coordinates. Third-axis slope and
the two unit steps are conclusions, not chart fields. -/
open Finset
namespace OrchardAudit86.APGeo
open PoleStep Hole
open scoped Classical
noncomputable section

def xval (r : Rot) (p : Pt) : ℝ := (coord (first r) p : ℤ)
def yval (r : Rot) (p : Pt) : ℝ := (coord (second r) p : ℤ)

theorem read_diff (r : Rot) (p : Pt) :
    (coord (lineDir r .C) p : ℝ) = xval r p - yval r p := by
  cases r <;> simp [lineDir,coord,xval,yval,first,second] <;> ring

theorem read_stays (r : Rot) (p : Pt) (d : ℤ) :
    xval r (step p r .B d) = xval r p ∧ yval r (step p r .A d) = yval r p := by
  exact ⟨congrArg Int.cast (step_coord p r .B d),congrArg Int.cast (step_coord p r .A d)⟩

theorem read_axes {S : Finset Label} {x y : ℝ} (P : Patch S x y) (h : Germ P) :
    UnitAt (X S) x ∧ UnitAt (Y S) y := by
  have xl := P.h₁
  have yl := P.h₁'
  have xr := P.h₂
  have yr := P.h₂'
  rcases h.2 with ⟨l,r⟩|⟨l,r⟩ <;>
    simp only [l,r,hits,diag] at xl yl xr yr
  · have hx : P.xl = x-1 := by linarith only [xl]
    have hy : P.yl = y-1 := by linarith only [yl]
    have hx' : P.xr = x+1 := by linarith only [xr]
    have hy' : P.yr = y+1 := by linarith only [yr]
    exact ⟨⟨hx ▸ P.nxl,hx' ▸ P.nxr⟩,⟨hy ▸ P.nyl,hy' ▸ P.nyr⟩⟩
  · have hx : P.xl = x+1 := by linarith only [xl]
    have hy : P.yl = y+1 := by linarith only [yl]
    have hx' : P.xr = x-1 := by linarith only [xr]
    have hy' : P.yr = y-1 := by linarith only [yr]
    exact ⟨⟨hx' ▸ P.nxr,hx ▸ P.nxl⟩,⟨hy' ▸ P.nyr,hy ▸ P.nyl⟩⟩

/-- An observed patch that still uses the physical ordered axes at the two
specified labels. Its center is an actual three-point line. -/
def TruePatch {S : Finset Label} {x y : ℝ} (P : Patch S x y) : Prop :=
  ∀ l ∈ S, hits l x y → l = vert x ∨ l = horiz y ∨ l = P.center

/-- 'eligible' consists of the measured small-grid columns with both
old axes. The 'group' field is equality of the original group with the
fiber of its designated third-axis germ on these observations. -/
structure Chart (T : Finset Pt) (blocked : View → Pt → Prop) (r : Rot) where
  S : Finset Label
  normal : ∀ l ∈ S, Normal l
  eligible : Finset Pt
  patch : ∀ u ∈ eligible, Patch S (xval r u) (yval r u)
  true_patch : ∀ u (h : u ∈ eligible), TruePatch (patch u h)
  measured : ∀ u, vert (xval r u) ∈ S → horiz (yval r u) ∈ S →
    ¬blocked (r,true) u → ¬blocked (r,false) u → u ∈ eligible
  group : ∀ u, u ∈ T ↔ ∃ h : u ∈ eligible, Germ (patch u h)

variable {T : Finset Pt} {blocked : View → Pt → Prop} {r : Rot}

theorem Chart.units_at (C : Chart T blocked r) {u : Pt} (h : u ∈ T) :
    UnitAt (X C.S) (xval r u) ∧ UnitAt (Y C.S) (yval r u) := by
  obtain ⟨h',hg⟩ := (C.group u).mp h
  exact read_axes (C.patch u h') hg

theorem Chart.exact_at (C : Chart T blocked r) {u : Pt} (h : u ∈ T) :
    Exact C.S (xval r u) (yval r u) := by
  obtain ⟨h',hg⟩ := (C.group u).mp h
  intro l hl
  constructor
  · intro hv
    have he := C.true_patch u h' l hl hv
    rwa [hg.1] at he
  · rintro (he|he|he) <;> rw [he] <;> simp [hits,vert,horiz,diag]

theorem Chart.receiver (C : Chart T blocked r) (u : Pt) (d : ℤ)
    (hA : step u r .A d ∈ T) (hB : step u r .B d ∈ T)
    (hx : ¬blocked (r,true) u) (hy : ¬blocked (r,false) u) :
    u ∈ T ∨ ∀ q ∈ T, coord (lineDir r .C) q ≠ coord (lineDir r .C) u := by
  have vx := (C.units_at hB).1
  have vy := (C.units_at hA).2
  rw [(read_stays r u d).1] at vx
  rw [(read_stays r u d).2] at vy
  have h := C.measured u (mem_X.mp vx.1.1) (mem_Y.mp vy.1.1) hx hy
  rcases patch_dichotomy (C.patch u h) C.normal vx vy with hg|ho
  · exact .inl ((C.group u).mpr ⟨h,hg⟩)
  right
  intro q hq eq
  have hm := (C.patch u h).m₀
  rw [ho] at hm
  apply fourth_impossible (C.exact_at hq) hm
  rw [← read_diff,← read_diff,eq]

theorem axis_law (charts : ∀ r : Rot, Chart T blocked r) : AxisLaw T blocked :=
  fun u r d _ hA hB h₁ h₂ => (charts r).receiver u d hA hB h₁ h₂

theorem forced_change (charts : ∀ r : Rot, Chart T blocked r)
    {u : Pt} {r : Rot} {d : ℤ} (hu : u ∉ T) (hd : d ≠ 0)
    (h : ∀ i : Role, step u r i d ∈ T) :
    ∃ s : Bool, blocked (r,s) u :=
  leak (axis_law charts) hu hd h

#print axioms read_diff
#print axioms read_stays
#print axioms read_axes
#print axioms Chart.units_at
#print axioms Chart.exact_at
#print axioms Chart.receiver
#print axioms axis_law
#print axioms forced_change
end
end OrchardAudit86.APGeo
