import research.phase86.APGeoSystem
/-! The original-point observations imply the preselection row hypotheses
of the real multiscale bound. -/
open Orchard Finset
namespace OrchardAudit86.APGeo
open Anchor PoleStep Hole
open scoped Classical
noncomputable section
variable {γ : Type*} {g : γ} {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop} {r : Rot}

namespace RealChart
variable (C : RealChart S V τ A T center blocked r)

theorem source_at (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (owner : Set Point → γ × Pt) (ho : ∀ u ∈ T, owner (center u) = (g,u))
    (s : Bool) {p : Point} (hp : p ∈ S) {u : Pt} (hu : u ∈ T)
    (ep : C.F.lab p = slot s (anchor (r,s) u)) :
    (C.F.track (!s)).TrueSource S τ p (indexAt (r,s) u)
      (fun w => owner (columnLine S τ p w)) (g,u) := by
  obtain ⟨p',hp',q,hq,ep',eq,he,_,⟨f⟩⟩ := C.locate hu s
  have same := C.F.inj hp' hp (ep'.trans ep.symm)
  subst p'
  obtain ⟨l,hl,z,hz,_,_,_,el,ez,gl,gz⟩ := C.read_neighbors cut good hu s ep f
  refine ⟨q,hq,l,hl,z,hz,C.F.track_at (mem_erase.mp hq).2 eq,?_,?_,gl,gz,?_⟩
  · apply C.F.track_at (mem_erase.mp hl).2
    push_cast
    exact el
  · apply C.F.track_at (mem_erase.mp hz).2
    push_cast
    exact ez
  · dsimp only
    rw [column_eq cut hp hq,← he]
    exact ho u hu

theorem target_at (s : Bool) {p : Point} (hp : p ∈ S) {u : Pt}
    (ep : C.F.lab p = slot s (anchor (r,s) u))
    (sup : Supported T (r,s) u) (hb : blocked (r,s) u) :
    (C.F.track (!s)).TrueTarget S V A p (C.axis (!s)) (indexAt (r,s) u) := by
  obtain ⟨u',hu',hidx⟩ := sup.2
  obtain ⟨p',_,q,hq,_,eq,_⟩ := C.locate hu' s
  rw [hidx] at eq
  have hq₀ := (mem_erase.mp hq).2
  have ne : q ≠ p := fun e => slot_ne s _ _ (ep.symm.trans ((congrArg C.F.lab e.symm).trans eq))
  have hq' := mem_erase.mpr ⟨ne,hq₀⟩
  exact ⟨q,hq',C.F.track_at hq₀ eq,C.on_axis hq₀ eq,C.old_partner s hp hq' ep eq hb⟩

end RealChart

theorem actual_rows (C : ∀ r, RealChart S V τ A T center blocked r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (owner : Set Point → γ × Pt) (ho : ∀ u ∈ T, owner (center u) = (g,u)) :
    Rows S V τ A (fun p w => owner (columnLine S τ p w)) g T blocked := by
  rintro ⟨r,s⟩ j ⟨u,hu,ej⟩
  obtain ⟨p,hp,_,_,ep,_⟩ := (C r).locate hu s
  rw [ej] at ep
  refine ⟨p,hp,(C r).axis (!s),(C r).axis_line _,(C r).F.track (!s),?_,?_⟩
  · intro w hw he
    exact (C r).source_at cut good owner ho s hp hw (by rw [he]; exact ep)
  · intro w _ he hs hb
    exact (C r).target_at s hp (by rw [he]; exact ep) hs hb

theorem actual_axis_law (C : ∀ r, RealChart S V τ A T center blocked r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S) :
    AxisLaw T blocked :=
  axis_law fun r => (C r).chart cut good

theorem actual_bound (G : Finset γ) (T D : γ → Finset Pt)
    (center : γ → Pt → Set Point) (blocked : γ → View → Pt → Prop)
    (h : ℕ) (large : 10^26 ≤ h)
    (grid : ∀ g ∈ G, ∀ a ∈ D g, boxAt a h ⊆ T g)
    (C : ∀ g ∈ G, ∀ r, RealChart S V τ A (T g) (center g) (blocked g) r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A)
    (on_axis : Through S V A)
    (owner : Set Point → γ × Pt) (ho : ∀ g ∈ G, ∀ u ∈ T g, owner (center g u) = (g,u)) :
    (∑ g ∈ G, (D g).card) ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) :=
  ap_bound G T D blocked h (fun p w => owner (columnLine S τ p w)) large grid
    (fun g hg r => (C g hg r).chart cut good) cut good (APGeoRoom.propagate cut good rooms)
    on_axis (fun g hg => actual_rows (C g hg) cut good owner (ho g hg))


theorem geometric_bound (G : Finset γ) (T D : γ → Finset Pt)
    (center : γ → Pt → Set Point) (blocked : γ → View → Pt → Prop)
    (h : ℕ) (large : 10^26 ≤ h)
    (grid : ∀ g ∈ G, ∀ a ∈ D g, boxAt a h ⊆ T g)
    (C : ∀ g ∈ G, ∀ r, RealChart S V τ A (T g) (center g) (blocked g) r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A)
    (on_axis : Through S V A)
    (unique : Distinct G T center) :
    (∑ g ∈ G, (D g).card) ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) := by
  rcases G.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨owner,ho⟩ := owner_exists hne unique
  exact actual_bound G T D center blocked h large grid C cut good rooms on_axis owner ho

#print axioms geometric_bound
#print axioms RealChart.source_at
#print axioms RealChart.target_at
#print axioms actual_rows
#print axioms actual_axis_law
#print axioms actual_bound
end
end OrchardAudit86.APGeo
