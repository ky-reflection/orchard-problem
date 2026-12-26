import research.phase86.AnchorOrbit
import research.phase86.APGeoObserve

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep
variable {S : Finset Point} {τ : ℝ} {p q l r : Point}
  {L : Set Point} {f g : Track} {i j : ℤ}

theorem on_axis_unique (cut : Cut S τ) (hp : p ∈ S)
    (hL : IsLine L) (avoid : p ∉ L)
    (hl : l ∈ S.erase p) (hr : r ∈ S.erase p) (el : l ∈ L) (er : r ∈ L)
    (eq : slope τ p l = slope τ p r) : l = r := by
  by_contra ne
  have eq' := (point_line cut hp hl hr).mp eq
  have rp : r ∈ line p l := by rw [eq']; exact right_mem_line _ _
  have h : L = line p l :=
    (line_unique hL el er ne).trans (line_unique
      (show IsLine (line p l) from ⟨p,l,(mem_erase.mp hl).1.symm,rfl⟩)
      (right_mem_line _ _) rp ne).symm
  exact avoid (h.symm ▸ left_mem_line _ _)

def LocalTrack (S : Finset Point) (τ : ℝ) (p q : Point) (L : Set Point)
    (f : Track) (i : ℤ) : Prop :=
  IsLine L ∧ q ∈ L ∧ f.At i q ∧
  ∃ l ∈ S.erase p, ∃ r ∈ S.erase p,
    l ∈ L ∧ r ∈ L ∧ l ≠ r ∧ f.At (i-1) l ∧ f.At (i+1) r ∧
    Neighbors (columns S τ p) (slope τ p q) (slope τ p l) ∧
    Neighbors (columns S τ p) (slope τ p q) (slope τ p r)

theorem axis_orbit (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (a : LocalTrack S τ p q L f i) (b : LocalTrack S τ p q L g j) :
    f.orbit = g.orbit := by
  obtain ⟨hL,mq,hqf,l,hl,r,hr,el,er,ne,lf,rf,nl,nr⟩ := a
  obtain ⟨_,_,hqg,u,hu,v,hv,eu,ev,nu,ug,vg,lu,lv⟩ := b
  have avoid : p ∉ L := by
    intro mp
    have e : line p q = line p l :=
      (line_unique hL mp mq (mem_erase.mp hq).1.symm).symm.trans
        (line_unique hL mp el (mem_erase.mp hl).1.symm)
    exact nl.2.2.1 ((point_line cut hp hq hl).mpr e)
  have neq : slope τ p l ≠ slope τ p r :=
    fun eq => ne (on_axis_unique cut hp hL avoid hl hr el er eq)
  have pick (w : Point) (hw : w ∈ S.erase p) (ew : w ∈ L)
      (nw : Neighbors (columns S τ p) (slope τ p q) (slope τ p w)) :
      w = l ∨ w = r := by
    rcases third_neighbor nl nr neq nw with h|h
    · exact .inl (on_axis_unique cut hp hL avoid hw hl ew el h)
    exact .inr (on_axis_unique cut hp hL avoid hw hr ew er h)
  rcases pick u hu eu lu with e|e
  · subst u
    have h := (pick v hv ev lv).resolve_left nu.symm
    subst v
    exact Track.orbit_eq lf hqf rf ug hqg vg ne
  · subst u
    have h := (pick v hv ev lv).resolve_right nu.symm
    subst v
    exact Track.orbit_eq_rev lf hqf rf ug hqg vg ne

/-- Group names are unordered physical axis and integer-orbit pairs.
This definition uses every ordered pair of labels on the original true line. -/
abbrev AxisOrbit := Set Point × Set Point
abbrev Name := Set AxisOrbit

def nameAt (S : Finset Point) (τ : ℝ) (A : Point → Point → Set Point)
    (l : Set Point) : Name :=
  {z | ∃ p ∈ S, ∃ q ∈ S.erase p, line p q = l ∧
    ∃ (f : Track) (i : ℤ), LocalTrack S τ p q (A p q) f i ∧ z = (A p q,f.orbit)}

theorem recover_name {A : Point → Point → Set Point} {line₀ : Set Point} (cut : Cut S τ)
    (G : Name)
    (cover : ∀ p ∈ S, ∀ q ∈ S.erase p, line p q = line₀ →
      ∃ (f : Track) (i : ℤ), LocalTrack S τ p q (A p q) f i ∧ (A p q,f.orbit) ∈ G)
    (sample : ∀ z ∈ G, ∃ p ∈ S, ∃ q ∈ S.erase p, line p q = line₀ ∧
      ∃ (f : Track) (i : ℤ), LocalTrack S τ p q (A p q) f i ∧ z = (A p q,f.orbit)) :
    nameAt S τ A line₀ = G := by
  refine Set.Subset.antisymm ?_ (fun z hz => sample z hz)
  rintro z ⟨p,hp,q,hq,eq,f,i,ht,rfl⟩
  obtain ⟨g,j,hg,m⟩ := cover p hp q hq eq
  rw [axis_orbit cut hp hq ht hg]
  exact m

#print axioms on_axis_unique
#print axioms axis_orbit
#print axioms recover_name
end
end OrchardAudit86.Anchor
