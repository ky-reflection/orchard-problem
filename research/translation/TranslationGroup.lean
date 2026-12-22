import research.translation.ProjectionCore

/-!
Majority displacements. The ambient label group may be infinite.
Realizability on more than half the population is self-improving.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Votes
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ h k : G} {a b : Point} {T : Equiv.Perm Point}

structure Chart (S W : Finset Point) (κ : G) (g : Point → G) : Prop where
  model : GroupModel W κ g
  sub : W ⊆ S
  large : 1800 ≤ S.card
  gap : (S \ W).card ≤ 107
  budget : defects S ≤ S.card

theorem real_chart (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Gluing.Seed S p D ∧ (Run.region D p).card = 13 ∧
      ∃ (G : Type) (_ : AddCommGroup G) (κ : G) (g : Point → G),
        Chart S (Gluing.hull S (D.region p)) κ g := by
  obtain ⟨p,D,hs,hsize,ho,_⟩ := Projection.common_core hn hd
  obtain ⟨C,o,hc⟩ := hs.cover (Gluing.terminal hs)
  let _ := ProjectiveCubic.asGroup o (ProjectiveCubic.medial C)
  exact ⟨p,D,hs,hsize,_,inferInstance,ProjectiveCubic.star o o,ProjectiveCubic.label o,
    (ProjectiveCubic.group_model o (ProjectiveCubic.medial C) S).restrict hc,
    filter_subset _ _,hn,ho,hd⟩

def popular (S W : Finset Point) (g : Point → G) (h : G) :=
  S.card < 2 * (domain W g h).card

theorem realized (ht : Shift W g h T) (ha : a ∈ domain W g h) :
    T a ∈ W ∧ g (T a) = g a + h := by
  obtain ⟨ha,b,hb,he⟩ := mem_filter.mp ha
  rw [ht _ ha _ hb he]
  exact ⟨hb,he⟩

namespace Chart
variable (C : Chart S W κ g)
include C

theorem size : S.card ≤ W.card + 107 := by
  have := C.gap
  rw [card_sdiff_of_subset C.sub] at this
  omega

theorem support (ha : a ∈ W) (hb : b ∈ W) (he : g b = g a + h) :
    W.card ≤ (domain W g h).card + 216 + defectDegree S a + defectDegree S b := by
  have hd := domain_size (S := S) C.model ha hb
  rw [show g b - g a = h by rw [he]; abel] at hd
  have := miss_le C.sub ha
  have := miss_le C.sub hb
  have := C.gap
  omega

theorem cheap (hh : popular S W g h) :
    ∃ a ∈ W, ∃ b ∈ W, g b = g a + h ∧ defectDegree S a + defectDegree S b ≤ 4 := by
  obtain ⟨T,_,ht⟩ := extend C.model C.sub h
  unfold popular at hh
  obtain ⟨a,ha,hb,he,hcost⟩ := low_pair C.sub ht C.budget (r := 7) (by omega)
  have := C.support ha hb he
  have := C.large
  have := C.size
  obtain ⟨u,hu,hv,huv,hk⟩ := low_pair C.sub ht C.budget (r := 4) (by omega)
  exact ⟨u,hu,T u,hv,huv,hk⟩

theorem dense (hh : popular S W g h) :
    W.card ≤ (domain W g h).card + 220 := by
  obtain ⟨a,ha,b,hb,he,hcost⟩ := C.cheap hh
  have := C.support ha hb he
  omega

theorem zero_popular : popular S W g 0 := by
  have he : domain W g 0 = W :=
    filter_true_of_mem fun a ha => ⟨a,ha,by simp⟩
  unfold popular
  rw [he]
  have := C.large
  have := C.size
  omega

theorem neg_popular (hh : popular S W g h) : popular S W g (-h) := by
  obtain ⟨a,ha,b,hb,he,hcost⟩ := C.cheap hh
  have := C.support hb ha (show g a = g b + -h by rw [he]; abel)
  have := C.size
  have := C.large
  unfold popular
  omega

theorem add_popular (hh : popular S W g h) (hk : popular S W g k) :
    popular S W g (h+k) := by
  obtain ⟨T,_,ht⟩ := extend C.model C.sub h
  let A := domain W g h
  let B := domain W g k
  have sub : A.image T ⊆ W := image_subset_iff.mpr fun _ hx => (realized ht hx).1
  have hc := card_le_card (union_subset sub (show B ⊆ W from filter_subset _ _))
  have he := card_union_add_card_inter (A.image T) B
  rw [card_image_of_injective _ T.injective] at he
  have hi : A.image T ∩ B ⊆ (domain W g (h+k)).image T := by
    intro y hy
    obtain ⟨hi,hb⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,hg⟩ := (mem_filter.mp hb).2
    rw [(realized ht hx).2,add_assoc] at hg
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,z,hz,hg⟩,rfl⟩
  have := (card_le_card hi).trans card_image_le
  have ha : W.card ≤ A.card + 220 := C.dense hh
  have hb : W.card ≤ B.card + 220 := C.dense hk
  have := C.size
  have := C.large
  unfold popular
  omega

def group : AddSubgroup G where
  carrier := {h | popular S W g h}
  zero_mem' := C.zero_popular
  neg_mem' := C.neg_popular
  add_mem' := C.add_popular

theorem finite : (C.group : Set G).Finite := by
  apply ((W ×ˢ W).image fun z => g z.2 - g z.1).finite_toSet.subset
  intro h hh
  obtain ⟨a,ha,b,hb,he,_⟩ := C.cheap hh
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by simp [he]⟩

end Chart
#print axioms real_chart
#print axioms Chart.finite
end Orchard.RealRows.Translations
