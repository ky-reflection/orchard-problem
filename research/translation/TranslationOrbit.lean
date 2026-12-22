import research.translation.TranslationGroup

/-!
The original points occupy almost all of a single regular orbit.
Counts are on the observed points, with no assumption on the ambient group.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Votes
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ h k : G} {a b : Point}

namespace Chart
variable (C : Chart S W κ g)
include C

-- Even a small fixed positive fraction suffices for promotion.
theorem promote (hh : 4*S.card < 33*(domain W g h).card) : h ∈ C.group := by
  obtain ⟨T,_,ht⟩ := extend C.model C.sub h
  obtain ⟨a,ha,hb,he,hcost⟩ := low_pair C.sub ht C.budget (r := 32) hh
  have := C.support ha hb he
  have := C.large
  have := C.size
  change S.card < 2 * (domain W g h).card
  omega

theorem origin : ∃ a ∈ W, defectDegree S a ≤ 2 := by
  obtain ⟨a,ha,b,hb,he,hcost⟩ := C.cheap C.zero_popular
  rw [add_zero] at he
  have := C.model.inj hb ha he
  subst b
  exact ⟨a,ha,by omega⟩

def orbit (a : Point) := W.filter fun x => g x - g a ∈ C.group

theorem outliers (ha : a ∈ W) (hd : defectDegree S a ≤ 2) :
    (W \ C.orbit a).card ≤ 2 := by
  let B := W \ C.orbit a
  have hbig (x : Point) (hx : x ∈ B) : 2*S.card+1 ≤ 3 * defectDegree S x := by
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    have hn : g x - g a ∉ C.group := fun he => ho (mem_filter.mpr ⟨hx,he⟩)
    have := mt C.promote hn
    have := C.support ha hx (show g x = g a + (g x - g a) by abel)
    have := C.size
    have := C.large
    omega
  have ht := sum_le_sum hbig
  rw [sum_const,smul_eq_mul,← mul_sum] at ht
  have he := sum_le_sum_of_subset (f := defectDegree S)
    (show B ⊆ S from sdiff_subset.trans C.sub)
  rw [sum_defectDegree] at he
  have := C.budget
  change B.card ≤ 2
  by_contra! hk
  have := Nat.mul_le_mul_right (2*S.card+1) hk
  omega

def elements : Finset G := C.finite.toFinset

@[simp] theorem mem_elements : h ∈ C.elements ↔ h ∈ C.group :=
  Set.Finite.mem_toFinset _

def occupied (a : Point) := (C.orbit a).image fun x => g x - g a

theorem occupied_sub : C.occupied a ⊆ C.elements := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact C.mem_elements.mpr (mem_filter.mp hx).2

theorem occupied_size : (C.occupied a).card = (C.orbit a).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact C.model.inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (sub_left_inj.mp he)

-- Count pairs (observed point, absent site) by the unique translation
-- connecting them. Each translation loses at most 220 points.
theorem holes_budget (a : Point) :
    (C.orbit a).card * (C.elements \ C.occupied a).card ≤ C.elements.card * 220 := by
  rw [← card_product, Nat.mul_comm _ 220]
  apply card_le_mul_card_image_of_maps_to (f := fun z : Point × G => z.2 - (g z.1 - g a))
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact C.mem_elements.mpr (C.group.sub_mem
      (C.mem_elements.mp (mem_sdiff.mp hy).1) (mem_filter.mp hx).2)
  intro δ hδ
  have hm := C.dense (C.mem_elements.mp hδ)
  have hd : (W \ domain W g δ).card ≤ 220 := by
    rw [card_sdiff_of_subset (show domain W g δ ⊆ W from filter_subset _ _)]
    omega
  refine le_trans ?_ hd
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro hm'
    obtain ⟨_,y,hy',hg⟩ := mem_filter.mp hm'
    have hf : g y - g a = z.2 := by rw [hg,← he]; abel
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨y,mem_filter.mpr
      ⟨hy',hf.symm ▸ C.mem_elements.mp (mem_sdiff.mp hy).1⟩,hf⟩)
  · intro z hz w hw he
    apply Prod.ext he
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hw).2
    rw [he] at h₁
    exact sub_left_inj.mp (h₁.trans h₂.symm)

theorem regular_orbit :
    ∃ a ∈ W, defectDegree S a ≤ 2 ∧ S.card ≤ (C.orbit a).card + 109 ∧
      (C.elements \ C.occupied a).card ≤ 252 ∧
      S.card ≤ C.elements.card + 109 ∧ C.elements.card ≤ S.card + 252 := by
  obtain ⟨a,ha,hd⟩ := C.origin
  have hs := C.size
  have ho := C.outliers ha hd
  rw [card_sdiff_of_subset (show C.orbit a ⊆ W from filter_subset _ _)] at ho
  have he := card_sdiff_add_card_eq_card (C.occupied_sub (a := a))
  rw [C.occupied_size] at he
  have hn := C.large
  have hm : 1691 ≤ (C.orbit a).card := by omega
  have hb := C.holes_budget a
  have h : (C.elements \ C.occupied a).card ≤ 252 := by
    by_contra! h
    let m := (C.orbit a).card
    let r := (C.elements \ C.occupied a).card
    have hp := mul_nonneg (show (0:ℤ) ≤ m - 1691 by unfold m; omega)
      (show (0:ℤ) ≤ r - 253 by unfold r; omega)
    have ht : (m:ℤ)*r ≤ (r+(m:ℤ))*220 := by
      rw [← he] at hb
      exact_mod_cast hb
    have hm' : (1691:ℤ) ≤ m := by unfold m; omega
    have hr' : (253:ℤ) ≤ r := by unfold r; omega
    linarith only [hp,ht,hm',hr']
  have := card_le_card (show C.orbit a ⊆ S from (filter_subset _ _).trans C.sub)
  exact ⟨a,ha,hd,by omega,h,by omega,by omega⟩

end Chart
#print axioms Chart.regular_orbit
end Orchard.RealRows.Translations
