import Orchard.PencilConnection
import Orchard.PencilChains

/-!
# The site budget over all real gaps

Every mark consumes at least one site plus one for each adjacent
gap. A mark with both neighbours present has positive discriminant,
so these three sites are distinct. Interior site sets of the gaps
are disjoint from each other and from all marked sites.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)}
  {T : Finset ℝ} {M : Finset (ℝ × ℝ)}

theorem marked_sum (hc : GridClosed P) (hm : ∀ t ∈ T, p.Marked P t) :
    T.card + 2*(pencilGaps p.profile.discr T).card ≤ ∑ t ∈ T, (p.band P {t}).card := by
  let G := pencilGaps p.profile.discr T
  let L := G.image Prod.fst
  let R := G.image Prod.snd
  have hg : G ⊆ pencilLinks T := pencilGaps.subset _ _
  have hl : L ⊆ T := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (mem_pencilLinks.mp (hg he)).1
  have hr : R ⊆ T := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (mem_pencilLinks.mp (hg he)).2.1
  have hlc : L.card = G.card := card_image_of_injOn ((pencilLinks.first_inj T).mono hg)
  have hrc : R.card = G.card := card_image_of_injOn ((pencilLinks.last_inj T).mono hg)
  have hh : ∀ t ∈ T, 1+(if t ∈ L then 1 else 0)+(if t ∈ R then 1 else 0)
      ≤ (p.band P {t}).card := by
    intro t ht
    have h₂ := (hm t ht).two
    by_cases ht₁ : t ∈ L
    · by_cases ht₂ : t ∈ R
      · have h₃ := (hm t ht).three hc (pencilGaps.positive
          (fun u hu => (hm u hu).regular hc) ht₁ ht₂)
        rw [ite_eq_left ht₁,ite_eq_left ht₂]
        exact h₃
      rw [ite_eq_left ht₁,ite_eq_right ht₂]
      exact h₂
    rw [ite_eq_right ht₁]
    split <;> omega
  have hs := Finset.sum_le_sum hh
  have hfl : T.filter (· ∈ L) = L := by
    ext u
    exact mem_filter.trans ⟨And.right,fun hu => ⟨hl hu,hu⟩⟩
  have hfr : T.filter (· ∈ R) = R := by
    ext u
    exact mem_filter.trans ⟨And.right,fun hu => ⟨hr hu,hu⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,hfl,hfr,hlc,hrc,sum_const,
    smul_eq_mul,mul_one,Nat.cast_id] at hs
  change T.card + 2 * G.card ≤ _
  omega

theorem bands_sum (p : PencilAxes K) (P : Finset (Pt K)) (hg : M ⊆ pencilLinks T) :
    (∑ t ∈ T, (p.band P {t}).card) +
      (∑ e ∈ M, (p.band P (Set.Ioo e.1 e.2)).card) ≤ P.card := by
  let f (t : ℝ) := p.band P {t}
  let g (e : ℝ × ℝ) := p.band P (Set.Ioo e.1 e.2)
  have hf : (T : Set ℝ).PairwiseDisjoint f := by
    intro u _ v _ huv
    exact p.band_disjoint P (Set.disjoint_singleton.mpr huv)
  have he : (M : Set (ℝ × ℝ)).PairwiseDisjoint g := by
    intro e he e' he' hn
    exact p.band_disjoint P (pencilLinks.disjoint (hg he) (hg he') hn)
  have hd : Disjoint (T.biUnion f) (M.biUnion g) := by
    rw [Finset.disjoint_left]
    intro r hr hq
    obtain ⟨t,ht,h₁⟩ := mem_biUnion.mp hr
    obtain ⟨e,he,h₂⟩ := mem_biUnion.mp hq
    have hp : p.param r.rep = t := (mem_band.mp h₁).2.2
    exact (mem_pencilLinks.mp (hg he)).2.2.2 _ ht (hp ▸ (mem_band.mp h₂).2.2)
  have h₁ : T.biUnion f ⊆ P := by
    intro r hr
    obtain ⟨_,_,hr⟩ := mem_biUnion.mp hr
    exact (mem_band.mp hr).1
  have h₂ : M.biUnion g ⊆ P := by
    intro r hr
    obtain ⟨_,_,hr⟩ := mem_biUnion.mp hr
    exact (mem_band.mp hr).1
  have hh := card_le_card (Finset.union_subset h₁ h₂)
  rw [card_union_of_disjoint hd,card_biUnion hf,card_biUnion he] at hh
  exact hh

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.marked_sum
#print axioms Orchard.ProjectiveCubic.PencilAxes.bands_sum
