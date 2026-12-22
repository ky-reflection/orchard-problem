import research.translation.TranslationDecode

/-!
Representatives on a common set identify the groups canonically.
No comparison of the ambient elliptic curve coordinates is required.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Votes
variable {S W V B : Finset Point} {G L : Type*} [AddCommGroup G] [AddCommGroup L]
  {g : Point → G} {f : Point → L} {κ : G} {κ' : L} {P Q : Point × Point}

theorem light.mono (h : light S B P) (hi : B ⊆ W) : light S W P :=
  ⟨hi h.1,hi h.2.1,h.2.2⟩

namespace Chart
variable (C : Chart S W κ g) (D : Chart S V κ' f)
include C

theorem restrict (hi : B ⊆ W) (hb : (S \ B).card ≤ 107) : Chart S B κ g :=
  ⟨C.model.restrict hi,hi.trans C.sub,C.large,hb,C.budget⟩

theorem base_reps (hi : B ⊆ W) (hb : (S \ B).card ≤ 107) (h : C.group) :
    ∃ P, light S B P ∧ delta g P = h.val := by
  let C₀ := C.restrict hi hb
  apply (C₀.representatives _).mp
  apply C₀.promote
  obtain ⟨T,_,ht⟩ := extend C.model C.sub h.val
  let A := domain W g h.val
  let E := S \ B
  have sub : A ⊆ domain B g h.val ∪ E ∪ E.image T.symm := by
    intro x hx
    have hx' := (mem_filter.mp hx).1
    obtain ⟨hy,he⟩ := realized ht hx
    by_cases h₁ : x ∈ B
    · by_cases h₂ : T x ∈ B
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h₁,T x,h₂,he⟩))
      exact mem_union_right _ (mem_image.mpr ⟨T x,mem_sdiff.mpr ⟨C.sub hy,h₂⟩,T.symm_apply_apply x⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨C.sub hx',h₁⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (domain B g h.val) E
  have := card_image_le (f := T.symm) (s := E)
  have ha : W.card ≤ A.card + 220 := C.dense h.property
  have := C.size
  have := C.large
  change E.card ≤ 107 at hb
  omega

def identifies (B : Finset Point) (e : C.group ≃+ D.group) :=
  ∀ h : C.group, ∀ P, light S B P → delta g P = h.val → delta f P = (e h).val

include D
theorem canonical (hi : B ⊆ W) (hj : B ⊆ V) (hb : (S \ B).card ≤ 107) :
    ∃! e : C.group ≃+ D.group, C.identifies D B e := by
  let C₀ := C.restrict hi hb
  let D₀ := D.restrict hj hb
  choose R hR hr using C.base_reps hi hb
  let F : C.group → D.group := fun h =>
    ⟨delta f (R h),(D.representatives _).mpr ⟨_,(hR h).mono hj,rfl⟩⟩
  have key (h : C.group) (P : Point × Point) (hP : light S B P) :
      delta g P = h.val ↔ delta f P = (F h).val := by
    change _ ↔ delta f P = delta f (R h)
    rw [← hr h,← C₀.same_step hP (hR h),← D₀.same_step hP (hR h)]
  have hf : Function.Bijective F := by
    constructor
    · intro h k he
      apply Subtype.ext
      rw [← hr h]
      exact (key k (R h) (hR h)).mpr (congrArg Subtype.val he)
    intro k
    obtain ⟨P,hP,hk⟩ := D.base_reps hj hb k
    let h : C.group := ⟨delta g P,(C.representatives _).mpr ⟨_,hP.mono hi,rfl⟩⟩
    exact ⟨h,Subtype.ext (((key h P hP).mp rfl).symm.trans hk)⟩
  have add (h k : C.group) : F (h+k) = F h + F k := by
    have hsum := (C₀.majority_sum (hR h) (hR k) (hR (h+k))).mpr (by
      rw [hr,hr,hr,AddSubgroup.coe_add])
    exact Subtype.ext ((D₀.majority_sum (hR h) (hR k) (hR (h+k))).mp hsum).symm
  let e : C.group ≃+ D.group := { Equiv.ofBijective F hf with map_add' := add }
  refine ⟨e,fun h P hP => (key h P hP).mp,?_⟩
  intro e' he
  ext h
  exact (he h _ (hR h) (hr h)).symm

theorem compatible (hi : B ⊆ W) (hj : B ⊆ V) (hb : (S \ B).card ≤ 107)
    {e : C.group ≃+ D.group} (he : C.identifies D B e)
    (h : C.group) {T U : Equiv.Perm Point}
    (ht : Shift W g h.val T) (hu : Shift V f (e h).val U) :
    dist S T U ≤ 327 := by
  obtain ⟨P,hP,hp⟩ := C.base_reps hi hb h
  have hq := he h P hP hp
  let C₀ := C.restrict hi hb
  let D₀ := D.restrict hj hb
  have ht' : Shift B g (delta g P) T := by
    rw [hp]
    exact fun x hx y hy => ht x (hi hx) y (hi hy)
  have hu' : Shift B f (delta f P) U := by
    rw [hq]
    exact fun x hx y hy => hu x (hj hx) y (hj hy)
  have sub : S.filter (fun x => T x ≠ U x) ⊆ S \ usable S B P := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun hy => hn
      ((C₀.read hP ht' hy).1.unique (D₀.read hP hu' hy).1)⟩
  have := card_le_card sub
  rw [card_sdiff_of_subset (show usable S B P ⊆ S from (filter_subset _ _).trans C₀.sub)] at this
  have := C₀.usable_size hP
  have := C₀.size
  unfold dist
  omega

end Chart
#print axioms Chart.canonical
#print axioms Chart.compatible
open Gluing
open _root_.Orchard.RealRows.Projection (heavy cost_cap dichotomy)

-- Every sufficiently expanded seed contains the SAME incidence-defined
-- set B. The arrangement and threshold are chosen only once.
theorem universal_base (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ B ⊆ S, (S \ B).card ≤ 107 ∧
      ∀ p D, Seed S p D → 108 ≤ (hull S (D.region p)).card →
        B ⊆ hull S (D.region p) := by
  obtain ⟨hsp,hl⟩ := Votes.initial (by omega : 500 ≤ S.card) hd
  obtain ⟨c,_,hc⟩ := Votes.real_budget hsp hl
  let E := heavy c (S.card - 107)
  have hb : E.card ≤ 107 := by
    have he := cost_cap c (S.card - 107)
    change 8 * ((S.card - 107 : ℕ) : ℤ) * (E.card : ℤ) ≤ _ at he
    rw [Int.ofNat_sub (by omega : 107 ≤ S.card)] at he
    norm_num at he
    by_contra! hh
    have ht := Int.mul_le_mul_of_nonneg_left (show (108:ℤ) ≤ E.card by omega)
      (show (0:ℤ) ≤ 8 * ((S.card : ℤ) - 107) by omega)
    have hn' : (1800:ℤ) ≤ S.card := by omega
    linarith only [hc,ht,he,hn',show (defects S:ℤ) ≤ S.card by omega,
      Int.natCast_nonneg (highPoints S).card,Int.natCast_nonneg (richCost S)]
  refine ⟨S \ E,sdiff_subset,?_,?_⟩
  · apply le_trans _ hb
    apply card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact by_contra fun h => hx' (mem_sdiff.mpr ⟨hx,h⟩)
  intro p D hs hm
  let H := hull S (D.region p)
  have he : (S \ H).card ≤ 107 :=
    (card_le_card (Projection.cut c hs)).trans (dichotomy c hn (by omega) hs hm)
  rw [card_sdiff_of_subset (show H ⊆ S from filter_subset _ _)] at he
  intro x hx
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  by_contra h
  have hy : x ∈ heavy c H.card := Projection.cut c hs (mem_sdiff.mpr ⟨hx,h⟩)
  have ht := (mem_filter.mp hy).2
  exact ho (mem_filter.mpr ⟨hx,by omega⟩)

#print axioms universal_base
end Orchard.RealRows.Translations
