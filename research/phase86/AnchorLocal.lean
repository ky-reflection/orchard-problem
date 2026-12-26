import research.phase86.AnchorOverlap

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point}

/-- A single observed AP column has its own coordinate system.
No consistency with the choices made for other columns is required. -/
def AtLine (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (l : Set Point) : Prop :=
  ∃ (T : Finset Pt) (center : Pt → Set Point) (blocked : View → Pt → Prop),
    l ∈ T.image center ∧
    ∃ C : Charts S V τ A T center blocked, Aligned C ∧ Faithful C ∧ ∀ r, SecondRing (C r)

/-- A cover by arbitrary independently observed charts can be reduced to
disjoint full images, with no loss of true centers. -/
theorem disjoint_images (G : Finset (Finset (Set Point)))
    (T : Finset (Set Point) → Finset Pt) (L : Finset (Set Point) → Pt → Set Point)
    (B : Finset (Set Point) → View → Pt → Prop)
    (eq : ∀ g ∈ G, g = (T g).image (L g))
    (C : ∀ g ∈ G, Charts S V τ A (T g) (L g) (B g))
    (align : ∀ g (hg : g ∈ G), Aligned (C g hg))
    (read : ∀ g (hg : g ∈ G), Faithful (C g hg))
    (cut : Cut S τ) (good : V ⊆ tripleLines S) (coh : Coherent S V A) :
    Distinct G T L := by
  intro g hg u hu j hj v hv e
  have same : g = j := by
    rw [eq g hg,eq j hj]
    exact Subset.antisymm
      (all_centers (C g hg) (C j hj) cut good coh (align g hg) (read j hj) hu hv e)
      (all_centers (C j hj) (C g hg) cut good coh (align j hj) (read g hg) hv hu e.symm)
  subst j
  exact ⟨rfl,center_inj (C g hg) cut good hu hv e⟩

theorem local_bound (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (localData : ∀ l ∈ D, AtLine S V τ A l)
    (deep : ∀ l ∈ D, Deep S V τ h l) :
    D.card ≤ apCost * (2*defects S + 6*(tripleLines S \ V).card) := by
  unfold AtLine at localData
  choose! t m b cover frame using localData
  let G := D.image fun l => (t l).image (m l)
  have ex : ∀ g ∈ G, ∃ (T : Finset Pt) (L : Pt → Set Point) (B : View → Pt → Prop),
      g = T.image L ∧
      ∃ C : Charts S V τ A T L B, Aligned C ∧ Faithful C ∧ ∀ r, SecondRing (C r) := by
    intro g hg
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hg
    exact ⟨t l,m l,b l,rfl,frame l hl⟩
  choose! T L B eq ch using ex
  choose C sync rd next using ch
  let J := fun g => (T g).filter fun u => L g u ∈ D
  have sub : D ⊆ G.biUnion fun g => (J g).image (L g) := by
    intro l hl
    let g := (t l).image (m l)
    have hg : g ∈ G := mem_image_of_mem _ hl
    have h : l ∈ (T g).image (L g) := (eq g hg) ▸ cover l hl
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,e.symm ▸ hl⟩,e⟩⟩
  have grid : ∀ g ∈ G, ∀ u ∈ J g, boxAt u h ⊆ T g := by
    intro g hg u hu
    obtain ⟨m',n⟩ := mem_filter.mp hu
    exact deep_box (C g hg) cut good rooms through coh (next g hg) m' (deep _ n)
  have inj := disjoint_images G T L B eq C sync rd cut good coh
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun g _ => card_image_le)).trans
    (geometric_bound G T J L B h large grid C cut good rooms through inj)

#print axioms disjoint_images
#print axioms local_bound
end
end OrchardAudit86.Anchor
