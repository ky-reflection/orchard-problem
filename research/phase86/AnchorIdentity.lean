import research.phase86.AnchorTotal
import research.phase86.APGeoLock

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole
variable {γ : Type*} {S : Finset Point} {V : Finset (Set Point)}
    {τ : ℝ} {A : Point → Point → Set Point} {p q : Point}

def columnLine (S : Finset Point) (τ : ℝ) (p : Point) (w : ℝ) : Set Point :=
  if h : (partners S τ p w).Nonempty then line p h.choose else ∅

theorem column_eq (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p) :
    columnLine S τ p (slope τ p q) = line p q := by
  have h : (partners S τ p (slope τ p q)).Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  rw [columnLine,dite_eq_left h]
  exact (point_line cut hp (mem_filter.mp h.choose_spec).1 hq).mp
    (mem_filter.mp h.choose_spec).2

def Distinct (G : Finset γ) (T : γ → Finset Pt) (center : γ → Pt → Set Point) :=
  ∀ g ∈ G, ∀ u ∈ T g, ∀ j ∈ G, ∀ v ∈ T j, center g u = center j v → g = j ∧ u = v

theorem owner_exists {G : Finset γ} {T : γ → Finset Pt}
    {center : γ → Pt → Set Point} (hne : G.Nonempty) (inj : Distinct G T center) :
    ∃ owner : Set Point → γ × Pt, ∀ g ∈ G, ∀ u ∈ T g, owner (center g u) = (g,u) := by
  have aux (l : Set Point) : ∃ z : γ × Pt,
      ∀ g ∈ G, ∀ u ∈ T g, center g u = l → z = (g,u) := by
    by_cases h : ∃ g ∈ G, ∃ u ∈ T g, center g u = l
    · obtain ⟨j,hj,v,hv,eq⟩ := h
      refine ⟨(j,v),fun g hg u hu e => ?_⟩
      obtain ⟨rfl,rfl⟩ := inj j hj v hv g hg u hu (eq.trans e.symm)
      rfl
    exact ⟨(hne.choose,0),fun g hg u hu e => (h ⟨g,hg,u,hu,e⟩).elim⟩
  choose f hf using aux
  exact ⟨f,fun g hg u hu => hf _ g hg u hu rfl⟩

#print axioms column_eq
#print axioms owner_exists

end
end OrchardAudit86.Anchor
