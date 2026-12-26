import research.phase86.AnchorCanonical

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep Hole APGeo

variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop} {r : Rot}

/-- A support is attached to the true line and the partner, independently of
which of the other two labels was used as its observer. -/
def Coherent (S : Finset Point) (V : Finset (Set Point)) (A : Point → Point → Set Point) :=
  ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S.erase p, q ≠ r → line p q ∈ V →
    line p q = line r q → A p q = A r q

def Linked (S : Finset Point) (τ : ℝ) (l m : Set Point) :=
  ∃ p ∈ S, ∃ q ∈ S.erase p, ∃ u ∈ S.erase p, l = line p q ∧ m = line p u ∧
    Neighbors (columns S τ p) (slope τ p q) (slope τ p u)

def Deep (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) :
    ℕ → Set Point → Prop
  | 0, l => l ∈ V
  | n+1, l => l ∈ V ∧ ∀ m, Linked S τ l m → Deep S V τ n m

theorem deep_mem {n : ℕ} {l : Set Point} (h : Deep S V τ n l) : l ∈ V := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem unmarked (cut : Cut S τ) {p q : Point} (hp : p ∈ S) (hq : q ∈ S.erase p)
    (h : line p q ∈ V) : slope τ p q ∉ marks S V τ p := by
  intro m
  obtain ⟨r,hr,e⟩ := mem_image.mp m
  obtain ⟨hr',bad⟩ := mem_filter.mp hr
  exact bad ((point_line cut hp hr' hq).mp e |>.symm ▸ h)

theorem axis_next (cut : Cut S τ) (prop : Propagate S V τ A) (through : Through S V A)
    {p q x : Point} (hp : p ∈ S) (hq : q ∈ S.erase p) (hx : x ∈ S.erase p)
    (old : line p q ∈ V) (next : line p x ∈ V)
    (adj : Neighbors (columns S τ p) (slope τ p q) (slope τ p x))
    (on : x ∈ A p q) : A p x = A p q := by
  have eq := prop p hp _ _ adj (unmarked cut hp hq old) (unmarked cut hp hx next)
  have h : A p q ∈ observed S τ A p (slope τ p x) := by
    rw [← eq]
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,rfl⟩
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  obtain ⟨hv',ev⟩ := mem_filter.mp hv
  have ex := (point_line cut hp hv' hx).mp ev
  have hvq : v ∈ A p q := by
    rw [← e]
    exact (through p hp v hv' (ex.symm ▸ next)).1
  obtain ⟨mq,lq⟩ := through p hp q hq old
  have avoid : p ∉ A p q := by
    intro h
    have e₁ := line_unique lq h mq (mem_erase.mp hq).1.symm
    have e₂ := line_unique lq h on (mem_erase.mp hx).1.symm
    exact adj.2.2.1 ((point_line cut hp hq hx).mpr (e₁.symm.trans e₂))
  exact (congrArg (A p) (on_axis_unique cut hp lq avoid hv' hx hvq on ev)).symm.trans e

/-- Two actual partners of a neighboring direction. The old central label p
remains the third label, which rules out the opposite diagonal. -/
theorem receive_diag (C : RealChart S V τ A T center blocked r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {v : Pt} {x y p : Point} (hx : x ∈ S) (hy : y ∈ S) (hp : p ∈ S)
    (ex : C.F.lab x = vert (xval r v)) (ey : C.F.lab y = horiz (yval r v))
    (ep : C.F.lab p = diag (xval r v + yval r v))
    (trueLine : line x y ∈ V) (ax : A y x = C.axis true) (ay : A x y = C.axis false)
    (ux : UnitAt (X C.F.labels) (xval r v)) (uy : UnitAt (Y C.F.labels) (yval r v)) :
    v ∈ T ∧ center v = line x y := by
  have hv := C.complete v x y hx hy ex ey trueLine ay ax
  let M := C.ringAt v hv
  have eqx : M.p = x := C.F.inj M.fy.hp hx (M.fx.eq.trans ex.symm)
  have eqy : M.q = y := C.F.inj M.fx.hp hy (M.fy.eq.trans ey.symm)
  have pt := M.true_patch cut (by
    rw [eqx,eqy]; exact good trueLine)
  have gc : M.hasOrbit := by
    rcases patch_dichotomy (M.patch cut) C.F.norm ux uy with h|h
    · exact h
    have c : diag (xval r v+yval r v) ∈ C.F.labels :=
      mem_image.mpr ⟨p,hp,ep⟩
    have a := pt _ c (by simp [hits,APGeo.diag])
    rcases a with a|a|a
    · have b := congrArg Label.b a
      norm_num [APGeo.diag,vert] at b
    · have b := congrArg Label.a a
      norm_num [APGeo.diag,horiz] at b
    · have b := congrArg Label.b (a.trans h)
      norm_num [APGeo.diag,APGeo.rev] at b
  exact ⟨(C.group v).mpr ⟨hv,gc⟩,(C.column v hv).trans (congrArg₂ line eqx eqy)⟩

#print axioms deep_mem
#print axioms unmarked
#print axioms axis_next
#print axioms receive_diag

end
end OrchardAudit86.Anchor
