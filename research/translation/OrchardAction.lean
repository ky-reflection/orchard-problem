import research.translation.TranslationCanonical

/-!
An incidence-level statement on the original finite set. The finite group
is the index group, not the entire (possibly infinite) cubic group.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Gluing
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ : G} {a b : Point}

namespace Chart
variable (C : Chart S W κ g)
include C

-- Five distinct certified inputs force membership even for costly anchors.
theorem five (hn : 5 ≤ (Gluing.domain S W a b).card) : g b - g a ∈ C.group := by
  obtain ⟨p,hp,hd⟩ := C.origin
  have ho := C.outliers hp hd
  let E := W \ C.orbit p
  obtain ⟨R,_,ht⟩ := Votes.extend C.model C.sub (g b - g a)
  by_contra h
  have sub : Gluing.domain S W a b ⊆ E ∪ E.image R.symm := by
    intro x hx
    obtain ⟨hx,y,he⟩ := mem_filter.mp hx
    have hy := he.ends.2.2.2
    have eq : g y = g x + (g b - g a) := by
      linear_combination (norm := abel) he.sound C.model (Subset.refl _)
    by_cases h₁ : x ∈ C.orbit p
    · by_cases h₂ : y ∈ C.orbit p
      · have hi := C.group.sub_mem (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
        rw [show g y - g p - (g x - g p) = g b - g a by rw [eq]; abel] at hi
        exact (h hi).elim
      exact mem_union_right _ (mem_image.mpr
        ⟨y,mem_sdiff.mpr ⟨hy,h₂⟩,R.symm_apply_eq.mpr (ht x hx y hy eq).symm⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h₁⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have : (E.image R.symm).card ≤ E.card := card_image_le
  change E.card ≤ 2 at ho
  omega

theorem order : Nat.card C.group = C.elements.card := by
  change Nat.card (C.group : Set G) = _
  rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ C.finite]
  rfl

-- On the principal orbit the same coordinates simultaneously intertwine
-- all the translations and give the collinearity relation on distinct points.
theorem coordinates {T : C.group → Equiv.Perm Point}
    (ht : ∀ h, Votes.Shift W g h.val (T h)) :
    ∃ A ⊆ S, S.card ≤ A.card + 109 ∧ Nat.card C.group ≤ A.card + 252 ∧
      ∃ (f : Point → C.group) (c : C.group), Set.InjOn f ↑A ∧
        (∀ x ∈ A, ∀ y ∈ A, ∀ h, f y = f x + h → T h x = y) ∧
        ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ x → z ≠ y →
          (Collinear x y z ↔ f x + f y + f z = c) := by
  obtain ⟨p,hp,hd,hsize,hholes,_⟩ := C.regular_orbit
  let A := C.orbit p
  have hA : A ⊆ W := filter_subset _ _
  have hS := hA.trans C.sub
  change S.card ≤ A.card + 109 at hsize
  have hlarge : 1691 ≤ A.card := by have := C.large; omega
  have he := card_sdiff_add_card_eq_card (C.occupied_sub (a := p))
  rw [C.occupied_size] at he
  have hh : C.elements.card ≤ A.card + 252 := by unfold A; omega
  have hpa : p ∈ A := mem_filter.mpr ⟨hp,by simp⟩
  have hex : ∃ x ∈ A, ∃ y ∈ A, Regular S p x y := by
    by_contra hn
    have sub : A ⊆ Votes.miss S A p := by
      intro x hx
      exact mem_filter.mpr ⟨hx,fun hy => hn ⟨x,hx,hy⟩⟩
    have h := Votes.miss_le hS hpa
    rw [card_sdiff_of_subset hS] at h
    have := card_le_card sub
    omega
  obtain ⟨u,hu,v,hv,hr⟩ := hex
  let f : Point → C.group := fun x =>
    if hx : g x - g p ∈ C.group then ⟨g x - g p,hx⟩ else 0
  have hf (x : Point) (hx : x ∈ A) : (f x).val = g x - g p := by
    have hi : g x - g p ∈ C.group := (mem_filter.mp hx).2
    simp [f,hi]
  refine ⟨A,hS,hsize,by rwa [C.order],f,f p + f u + f v,?_,?_,?_⟩
  · intro x hx y hy heq
    have h := congrArg Subtype.val heq
    rw [hf x hx,hf y hy] at h
    exact C.model.inj (hA hx) (hA hy) (sub_left_inj.mp h)
  · intro x hx y hy k heq
    apply ht k _ (hA hx) _ (hA hy)
    have h := congrArg Subtype.val heq
    rw [AddSubgroup.coe_add,hf y hy,hf x hx] at h
    linear_combination (norm := abel) h
  intro x hx y hy z hz hxy hzx hzy
  rw [C.model.rule (hA hx) (hA hy) (hA hz) hxy hzx hzy,
    ← Subtype.val_injective.eq_iff,AddSubgroup.coe_add,AddSubgroup.coe_add,
    AddSubgroup.coe_add,AddSubgroup.coe_add,hf x hx,hf y hy,hf z hz,hf p hpa,hf u hu,hf v hv,
    ← hr.sum C.model hp (hA hu) (hA hv)]
  constructor <;> intro h <;> linear_combination (norm := abel) -h

end Chart

-- All constants count inputs, not fractions. The map T is fixed for
-- the whole group, as is the choice of representative R.
structure Recovery (S W : Finset Point) (K : Type*) [AddCommGroup K]
    (T : K → Equiv.Perm Point) (R : K → Point × Point) : Prop where
  order_lo : S.card ≤ Nat.card K + 109
  order_hi : Nat.card K ≤ S.card + 252
  identity : T 0 = 1
  preserves : ∀ h, ∀ x ∈ S, T h x ∈ S
  product : ∀ h k, dist S (T k ∘ T h) (T (h+k)) ≤ 440
  commute : ∀ h k, dist S (T k ∘ T h) (T h ∘ T k) ≤ 660
  separation : ∀ h k, h ≠ k → S.card ≤ dist S (T h) (T k) + 547
  reps : ∀ h, light S W (R h)
  plus : ∀ h k l, S.card < 2 * (triangle S (R h) (R k) (R l)).card ↔ h+k = l
  majority : ∀ h, S.card ≤ (Votes.major S (R h).1 (R h).2 (T h)).card + 368
  regular : ∃ A ⊆ S, S.card ≤ A.card + 109 ∧ Nat.card K ≤ A.card + 252 ∧
    ∃ (f : Point → K) (c : K), Set.InjOn f ↑A ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ h, f y = f x + h → T h x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ x → z ≠ y →
        (Collinear x y z ↔ f x + f y + f z = c)
  covers : ∀ a b, 5 ≤ (Gluing.domain S W a b).card →
    ∃ h, ∀ x y, Parallel S W a b x y → T h x = y

theorem Chart.recover (C : Chart S W κ g) :
    ∃ (T : C.group → Equiv.Perm Point) (R : C.group → Point × Point),
      Recovery S W C.group T R := by
  obtain ⟨T,h0,ht⟩ := C.family
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := C.regular_orbit
  choose R hr he using (fun h : C.group => (C.representatives h.val).mp h.property)
  refine ⟨T,R,by rwa [C.order],by rwa [C.order],h0,C.maps ht,C.product ht,
    C.commute ht,C.separated ht,hr,?_,?_,C.coordinates (fun h => (ht h).1),?_⟩
  · intro h k l
    rw [C.majority_sum (hr h) (hr k) (hr l),he,he,he,← AddSubgroup.coe_add]
    exact Subtype.val_injective.eq_iff
  · intro h
    apply C.ballot_support (hr h)
    rw [he]
    exact (ht h).1
  intro a b hn
  let h : C.group := ⟨g b - g a,C.five hn⟩
  refine ⟨h,?_⟩
  intro x y hp
  apply (ht h).1 _ hp.ends.2.2.1 _ hp.ends.2.2.2
  change g y = g x + (g b - g a)
  linear_combination (norm := abel) hp.sound C.model (Subset.refl _)

theorem orchard_action (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ (D.region p).card = 13 ∧
      let W := hull S (D.region p)
      (S \ W).card ≤ 107 ∧
      ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K)
        (T : K → Equiv.Perm Point) (R : K → Point × Point), Recovery S W K T R := by
  obtain ⟨p,D,hs,hm,G,inst,κ,g,C⟩ := real_chart hn hd
  obtain ⟨T,R,hr⟩ := C.recover
  exact ⟨p,D,hs,hm,C.gap,C.group,inferInstance,C.finite.to_subtype,T,R,hr⟩

#print axioms Chart.coordinates
#print axioms Chart.five
#print axioms orchard_action
end Orchard.RealRows.Translations
