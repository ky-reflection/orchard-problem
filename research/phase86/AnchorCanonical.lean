import research.phase86.AnchorNames
import research.phase86.APGeoRows

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop}

variable (C : Charts S V τ A T center blocked)

/-- The three cyclic charts read the very same three measured labels.
There is no relation here between distinct groups or between different centers. -/
def Aligned : Prop :=
  ∀ u ∈ T, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
    PairAt C u (.xy,true) x y ∧ PairAt C u (.yz,true) y z ∧ PairAt C u (.zx,true) z x

theorem paired_line {u : Pt} (h : u ∈ T) {x y : Point}
    (hx : x ∈ S) (hy : y ∈ S) (r : Rot) (pair : PairAt C u (r,true) x y) :
    x ≠ y ∧ center u = line x y := by
  obtain ⟨p,hp,q,hq,ep,eq,he,_⟩ := (C r).locate h true
  have px : p = x := (C r).F.inj hp hx (ep.trans pair.1.symm)
  have qy : q = y := (C r).F.inj (mem_erase.mp hq).2 hy (eq.trans pair.2.symm)
  subst p q
  exact ⟨(mem_erase.mp hq).1.symm,he⟩

theorem reverse_pair {u : Pt} {x y : Point} {r : Rot}
    (pair : PairAt C u (r,true) x y) : PairAt C u (r,false) y x := ⟨pair.2,pair.1⟩

theorem covers (good : V ⊆ tripleLines S) (sync : Aligned C) : CoversPairs C := by
  intro u hu p hp q hq e
  obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := sync u hu
  obtain ⟨xy,ex⟩ := paired_line C hu hx hy .xy a
  obtain ⟨yz,ey⟩ := paired_line C hu hy hz .yz b
  obtain ⟨zx,_⟩ := paired_line C hu hz hx .zx c
  have ht : line x y ∈ tripleLines S := by
    rw [← ex]
    obtain ⟨m,_⟩ := ((C .xy).group _).mp hu
    exact good ((C .xy).genuine _ m)
  have hzl : z ∈ line x y := by rw [← ex,ey]; exact right_mem_line _ _
  have pp : p ∈ line x y := by rw [← ex,← e]; exact left_mem_line _ _
  have qq : q ∈ line x y := by rw [← ex,← e]; exact right_mem_line _ _
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  rcases exact_three hx hy hz xy zx.symm yz ht hzl hp pp with rfl|rfl|rfl <;>
    rcases exact_three hx hy hz xy zx.symm yz ht hzl hq qq with h|h|h <;> subst q
  · exact (ne rfl).elim
  · exact ⟨_,a⟩
  · exact ⟨_,reverse_pair C c⟩
  · exact ⟨_,reverse_pair C a⟩
  · exact (ne rfl).elim
  · exact ⟨_,b⟩
  · exact ⟨_,c⟩
  · exact ⟨_,reverse_pair C b⟩
  · exact (ne rfl).elim

theorem read_name (cut : Cut S τ) (good : V ⊆ tripleLines S) (sync : Aligned C)
    {u : Pt} (hu : u ∈ T) : nameAt S τ A (center u) = signature C :=
  signature_at C cut good (covers C good sync) hu

theorem named_unique (G : Finset Name) (T : Name → Finset Pt)
    (center : Name → Pt → Set Point) (blocked : Name → View → Pt → Prop)
    (chart : ∀ g ∈ G, Charts S V τ A (T g) (center g) (blocked g))
    (names : ∀ g (hg : g ∈ G), signature (chart g hg) = g)
    (sync : ∀ g (hg : g ∈ G), Aligned (chart g hg))
    (cut : Cut S τ) (good : V ⊆ tripleLines S) :
    Distinct G T center := by
  intro g hg u hu j hj v hv e
  have a := (read_name (chart g hg) cut good (sync g hg) hu).trans (names g hg)
  have b := (read_name (chart j hj) cut good (sync j hj) hv).trans (names j hj)
  rw [e] at a
  have same := a.symm.trans b
  subst j
  exact ⟨rfl,center_inj (chart g hg) cut good hu hv e⟩

theorem named_bound (G : Finset Name) (T D : Name → Finset Pt)
    (center : Name → Pt → Set Point) (blocked : Name → View → Pt → Prop)
    (h : ℕ) (large : 10^26 ≤ h)
    (grid : ∀ g ∈ G, ∀ a ∈ D g, boxAt a h ⊆ T g)
    (chart : ∀ g ∈ G, Charts S V τ A (T g) (center g) (blocked g))
    (names : ∀ g (hg : g ∈ G), signature (chart g hg) = g)
    (sync : ∀ g (hg : g ∈ G), Aligned (chart g hg))
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A)
    (on_axis : Through S V A) :
    (∑ g ∈ G, (D g).card) ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) :=
  APGeo.geometric_bound G T D center blocked h large grid chart cut good rooms on_axis
    (named_unique G T center blocked chart names sync cut good)

#print axioms paired_line
#print axioms reverse_pair
#print axioms covers
#print axioms read_name
#print axioms named_unique
#print axioms named_bound
end
end OrchardAudit86.Anchor
