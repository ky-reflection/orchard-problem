import Orchard.PencilSites

/-!
# Quantizing the lengths of simple arcs

The distance between the endpoints is one site spacing more than
the number of interior sites, in units of that spacing. Counting
only interior sites makes this formula independent of orientation.
-/

noncomputable section
open scoped Classical
open Set

namespace Orchard.ProjectiveCubic

variable {K : Curve} {P : Finset (Pt K)} {a b c δ : ℝ} {x : ℝ → Pt K}

def innerSites (P : Finset (Pt K)) (x : ℝ → Pt K) (a b : ℝ) : Finset (Pt K) :=
  P.filter fun p => p ∈ x '' Ioo a b

@[simp] theorem mem_innerSites {p : Pt K} :
    p ∈ innerSites P x a b ↔ p ∈ P ∧ ∃ t ∈ Ioo a b, x t = p :=
  Finset.mem_filter

theorem innerSites_split (hc : c ∈ Ioo a b) (hp : x c ∈ P) :
    innerSites P x a b = insert (x c) (innerSites P x a c ∪ innerSites P x c b) := by
  ext p
  rw [Finset.mem_insert,Finset.mem_union,mem_innerSites,mem_innerSites,mem_innerSites]
  constructor
  · rintro ⟨ht,t,ht',rfl⟩
    rcases lt_trichotomy t c with h | rfl | h
    · exact .inr (.inl ⟨ht,t,⟨ht'.1,h⟩,rfl⟩)
    · exact .inl rfl
    exact .inr (.inr ⟨ht,t,⟨h,ht'.2⟩,rfl⟩)
  rintro (rfl | ⟨h,t,ht,rfl⟩ | ⟨h,t,ht,rfl⟩)
  · exact ⟨hp,c,hc,rfl⟩
  · exact ⟨h,t,⟨ht.1,ht.2.trans hc.2⟩,rfl⟩
  exact ⟨h,t,⟨hc.1.trans ht.1,ht.2⟩,rfl⟩

theorem innerSites_card (hi : InjOn x (Icc a b)) (hc : c ∈ Ioo a b) (hp : x c ∈ P) :
    (innerSites P x a b).card = (innerSites P x a c).card+(innerSites P x c b).card+1 := by
  have hl : Ioo a c ⊆ Icc a b := (Ioo_subset_Ioo le_rfl hc.2.le).trans Ioo_subset_Icc_self
  have hr : Ioo c b ⊆ Icc a b := (Ioo_subset_Ioo hc.1.le le_rfl).trans Ioo_subset_Icc_self
  have hn : x c ∉ innerSites P x a c ∪ innerSites P x c b := by
    rw [Finset.mem_union,mem_innerSites,mem_innerSites]
    rintro (⟨_,t,ht,he⟩|⟨_,t,ht,he⟩)
    · exact ht.2.ne (hi (hl ht) (Ioo_subset_Icc_self hc) he)
    exact ht.1.ne' (hi (hr ht) (Ioo_subset_Icc_self hc) he)
  have hd : Disjoint (innerSites P x a c) (innerSites P x c b) := by
    rw [Finset.disjoint_left]
    intro p hu hv
    obtain ⟨_,u,hu',rfl⟩ := mem_innerSites.mp hu
    obtain ⟨_,v,hv',he⟩ := mem_innerSites.mp hv
    exact (hu'.2.trans hv'.1).ne' (hi (hr hv') (hl hu') he)
  rw [innerSites_split hc hp,Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint hd]

theorem GridScale.count (hs : GridScale P δ) (h : UnitPath x a b) (hi : InjOn x (Icc a b))
    (hab : a < b) (ha : x a ∈ P) (hb : x b ∈ P) :
    b-a = ((innerSites P x a b).card+1:ℝ)*δ := by
  generalize he : (innerSites P x a b).card = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases (innerSites P x a b).eq_empty_or_nonempty with hz|hn
    · have h₀ : n = 0 := he.symm.trans (Finset.card_eq_zero.mpr hz)
      rw [h₀,Nat.cast_zero,zero_add,one_mul]
      apply hs.single h hab ha hb
      intro t ht hp
      have hm : x t ∈ innerSites P x a b := mem_innerSites.mpr ⟨hp,t,ht,rfl⟩
      exact Finset.notMem_empty _ (hz ▸ hm)
    obtain ⟨p,hp⟩ := hn
    obtain ⟨hp,c,hc,rfl⟩ := mem_innerSites.mp hp
    have he' := innerSites_card hi hc hp
    rw [he] at he'
    have h₁ := ih (innerSites P x a c).card (by omega) (h.restrict le_rfl hc.2.le)
      (hi.mono (Icc_subset_Icc le_rfl hc.2.le)) hc.1 ha hp rfl
    have h₂ := ih (innerSites P x c b).card (by omega) (h.restrict hc.1.le le_rfl)
      (hi.mono (Icc_subset_Icc hc.1.le le_rfl)) hc.2 hp hb rfl
    rw [he',Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.innerSites_card
#print axioms Orchard.ProjectiveCubic.GridScale.count
