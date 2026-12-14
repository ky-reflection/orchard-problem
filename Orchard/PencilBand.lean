import Orchard.PencilBranch

/-!
# Interior site sets over a real interval of directions

Each of the three simple root branches selects a disjoint subset
of the sites projecting into the open interval. At a marked
direction there are at least two sites, and at least three if the
discriminant is positive.
-/

noncomputable section
open scoped Classical
open Set

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)}
  {a b t : ℝ} {x y z : ℝ → Pt K} {f g : ℝ → ℝ}

def band (p : PencilAxes K) (P : Finset (Pt K)) (S : Set ℝ) :=
  P.filter fun r => p.den r.rep ≠ 0 ∧ p.param r.rep ∈ S

@[simp] theorem mem_band {S : Set ℝ} {r : Pt K} :
    r ∈ p.band P S ↔ r ∈ P ∧ p.den r.rep ≠ 0 ∧ p.param r.rep ∈ S :=
  Finset.mem_filter

theorem band_disjoint (p : PencilAxes K) (P : Finset (Pt K)) {S T : Set ℝ} (h : Disjoint S T) :
    Disjoint (p.band P S) (p.band P T) := by
  rw [Finset.disjoint_left]
  exact fun _ hs ht => Set.disjoint_left.mp h (mem_band.mp hs).2.2 (mem_band.mp ht).2.2

theorem Marked.two (h : p.Marked P t) : 2 ≤ (p.band P {t}).card := by
  obtain ⟨u,v,⟨r,hr,he⟩,⟨q,hq,hf⟩,hn⟩ := h
  have h₁ := p.coordinates he
  have h₂ := p.coordinates hf
  exact Finset.one_lt_card.mpr ⟨r,mem_band.mpr ⟨hr,h₁.1,h₁.2.1⟩,
    q,mem_band.mpr ⟨hq,h₂.1,h₂.2.1⟩,loc_distinct he hf hn⟩

theorem Marked.three (h : p.Marked P t) (hc : GridClosed P) (hd : 0 < p.profile.discr.eval t) :
    3 ≤ (p.band P {t}).card := by
  have ht := h.visible.strict hd
  obtain ⟨r,hr,he⟩ := h.site hc ht.left
  obtain ⟨q,hq,hf⟩ := h.site hc ht.middle
  obtain ⟨z,hz,hg⟩ := h.site hc ht.right
  have h₁ := p.coordinates he
  have h₂ := p.coordinates hf
  have h₃ := p.coordinates hg
  have hr' : r ∈ p.band P {t} := mem_band.mpr ⟨hr,h₁.1,h₁.2.1⟩
  have hq' : q ∈ p.band P {t} := mem_band.mpr ⟨hq,h₂.1,h₂.2.1⟩
  have hz' : z ∈ p.band P {t} := mem_band.mpr ⟨hz,h₃.1,h₃.2.1⟩
  have hn := loc_distinct he hf ht.xy.ne
  have ho := loc_distinct he hg (ht.xy.trans ht.yz).ne
  have hp := loc_distinct hf hg ht.yz.ne
  have hs : ({r,q,z} : Finset (Pt K)) ⊆ p.band P {t} := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,hr',hq',hz',and_self]
  have hh := Finset.card_le_card hs
  simpa [hn,ho,hp] using hh

def Tracks (p : PencilAxes K) (x : ℝ → Pt K) (s : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, Represents (x t) (p.loc t (s t))

theorem Tracks.inside (h : p.Tracks x f a b) :
    innerSites P x a b ⊆ p.band P (Ioo a b) := by
  intro q hq
  obtain ⟨hp,t,ht,rfl⟩ := mem_innerSites.mp hq
  have he := p.coordinates (h t (Ioo_subset_Icc_self ht))
  exact mem_band.mpr ⟨hp,he.1,he.2.1.symm ▸ ht⟩

theorem Tracks.disjoint (h : p.Tracks x f a b) (k : p.Tracks y g a b)
    (hne : ∀ t ∈ Ioo a b, f t ≠ g t) :
    Disjoint (innerSites P x a b) (innerSites P y a b) := by
  rw [Finset.disjoint_left]
  intro q hu hv
  obtain ⟨_,t,ht,rfl⟩ := mem_innerSites.mp hu
  obtain ⟨_,u,hu,he⟩ := mem_innerSites.mp hv
  have hr := h _ (Ioo_subset_Icc_self ht)
  have hs := k _ (Ioo_subset_Icc_self hu)
  have ht' := (p.coordinates hs).2
  rw [he] at ht'
  have h₁ : u=t := ht'.1.symm.trans (p.coordinates hr).2.1
  have h₂ : g u=f t := ht'.2.symm.trans (p.coordinates hr).2.2
  rw [h₁] at h₂
  exact hne t ht h₂.symm

theorem Tracks.packed (h : p.Tracks x p.profile.lower a b)
    (k : p.Tracks y p.profile.middle a b) (l : p.Tracks z p.profile.upper a b)
    (hd : ∀ t ∈ Ioo a b, 0 < p.profile.discr.eval t) :
    (innerSites P x a b).card+(innerSites P y a b).card+(innerSites P z a b).card ≤
      (p.band P (Ioo a b)).card := by
  have ht (t) (hu : t ∈ Ioo a b) := (PencilProfile.visible_of_pos (hd t hu)).strict (hd t hu)
  have h₁ := h.disjoint (P := P) k (fun t hu => (ht t hu).xy.ne)
  have h₂ := k.disjoint (P := P) l (fun t hu => (ht t hu).yz.ne)
  have h₃ := h.disjoint (P := P) l (fun t hu => ((ht t hu).xy.trans (ht t hu).yz).ne)
  rw [← Finset.card_union_of_disjoint h₁,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h₃,h₂⟩)]
  exact Finset.card_le_card (Finset.union_subset (Finset.union_subset h.inside k.inside) l.inside)

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.Marked.three
#print axioms Orchard.ProjectiveCubic.PencilAxes.Tracks.packed
