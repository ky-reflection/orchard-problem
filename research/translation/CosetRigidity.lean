import research.translation.TranslationOrbit
import Orchard.StarProjection
import Orchard.RestoreUpper

/-!
Rigidity for the linear defect budget. Use the entire smooth locus among
originals so no original on the selected coset is counted as a hole.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Rigidity
open Translations
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ : G} {B : Finset G}

-- e counts all outliers. Only k of them are outside the smooth locus
-- and can use the chord and tangent allowance.
theorem penalty (hm : GroupModel W κ g) (hw : W ⊆ S)
    (hx : ExteriorControl S W κ g) (hc : CompletionClosed κ B)
    (h₂ : ∀ t : G, (B.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : (flexes κ B).card ≤ 3) :
    let a := ((W.image g ∩ B).card : ℤ)
    let r := ((B \ W.image g).card : ℤ)
    let e := (S.card : ℤ) - a
    r*(a-r-12) + 2*e*(a-3*r-e-18) ≤ 2*((defects S : ℤ) - S.card + 3) := by
  intro a r e
  let k := (S \ W).card
  let u := (W.image g \ B).card
  have han : (S.card : ℤ) = a + (k+u : ℕ) := by
    have h := card_sdiff_add_card_inter (W.image g) B
    rw [hm.card_labels] at h
    have := card_sdiff_add_card_eq_card hw
    unfold a k u
    omega
  have hbn : (B.card : ℤ) = a + r := by
    have h := card_sdiff_add_card_inter B (W.image g)
    rw [inter_comm] at h
    unfold a r
    omega
  have hdel := hc.card_completionPairs_deleted_le (u := W.image g ∩ B) inter_subset_right h₂ h₃
  rw [sdiff_inter_self_right,hbn] at hdel
  have hcap := hm.capacity hw hc hx
  have hcap' : 6*(triples S : ℤ) ≤ ((completionPairs κ (W.image g ∩ B)).card : ℤ) +
      6*(k:ℤ)*(6+r) + 3*((k+u : ℕ):ℤ)*(((k+u : ℕ):ℤ)-1) := by
    have h' := Int.ofNat_le.mpr hcap
    have hp (l : ℕ) : ((l * (l-1) : ℕ) : ℤ) = (l : ℤ) * ((l : ℤ) - 1) := by
      rw [Nat.mul_sub_one,Int.ofNat_sub (Nat.le_mul_self _),Nat.cast_mul,mul_sub_one]
    rw [Nat.mul_assoc 3,Int.natCast_add,Int.natCast_mul (3 : ℕ),hp] at h'
    unfold k r u
    push_cast at h' ⊢
    simpa only [mul_assoc] using h'
  have hdef : 6*(triples S : ℤ) + 2*(defects S : ℤ) = (S.card : ℤ)*(S.card-1:ℤ) := by
    have h := int_pair_equation S
    unfold defects
    push_cast
    exact h
  have he : e = ((k+u : ℕ):ℤ) := by unfold e; omega
  rw [← he] at hcap'
  have he' : (S.card : ℤ) = a + e := by unfold e; omega
  have hpay : 0 ≤ (e-(k:ℤ))*(6+r) := mul_nonneg (by omega) (by unfold r; omega)
  rw [he'] at hdef ⊢
  change ((completionPairs κ (W.image g ∩ B)).card : ℤ) ≤
    (a+r)*(a+r)-3*(a+r)+6-3*r*(a-5) at hdel
  linarith only [hdef,hdel,hcap',hpay]

theorem no_edits {a e r : ℤ} (ha : 1691 ≤ a) (he : 0 ≤ e) (he' : e ≤ 109)
    (hr : 0 ≤ r) (hr' : r ≤ 252)
    (h : r*(a-r-12) + 2*e*(a-3*r-e-18) ≤ 6) : e = 0 ∧ r = 0 := by
  have h₁ := mul_nonneg hr (show 0 ≤ a-r-12-1427 by omega)
  have h₂ := mul_nonneg he (show 0 ≤ a-3*r-e-18-808 by omega)
  have : 1427*r + 1616*e ≤ 6 := by linarith only [h,h₁,h₂]
  omega

#print axioms penalty
#print axioms no_edits
-- The ambient group here will be the actual projective smooth point group.
-- Translation by g p identifies the abstract holes with the missing points.
theorem saturated (C : Chart S W κ g) :
    ∃ B : Finset G, CompletionClosed κ B ∧ S.card ≤ (W.image g ∩ B).card + 109 ∧
      (B \ W.image g).card ≤ 252 := by
  obtain ⟨p,hp,hd,hsize,hholes,_⟩ := C.regular_orbit
  let A := C.orbit p
  let B := C.elements.image fun h => h + g p
  have mem (x : G) : x ∈ B ↔ x - g p ∈ C.group := by
    unfold B
    rw [mem_image]
    constructor
    · rintro ⟨h,hh,rfl⟩
      rw [add_sub_cancel_right]
      exact C.mem_elements.mp hh
    exact fun h => ⟨_,C.mem_elements.mpr h,sub_add_cancel _ _⟩
  have hA : A ⊆ W := filter_subset _ _
  have hS := hA.trans C.sub
  have hret : A = retained W g B := by
    ext x
    simp only [A,Chart.orbit,retained,mem_filter,mem]
  have hcard : (W.image g ∩ B).card = A.card := by
    rw [← image_retained,← hret]
    exact (C.model.restrict hA).card_labels
  have he := card_sdiff_add_card_eq_card (C.occupied_sub (a := p))
  rw [C.occupied_size] at he
  change S.card ≤ A.card + 109 at hsize
  change _ + A.card = C.elements.card at he
  have hB : B.card = C.elements.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hr : (B \ W.image g).card ≤ 252 := by
    have h := card_sdiff_add_card_inter B (W.image g)
    rw [inter_comm,hcard,hB] at h
    omega
  refine ⟨B,?_,by rwa [hcard],hr⟩
  have hpa : p ∈ A := mem_filter.mpr ⟨hp,by simp⟩
  have hex : ∃ x ∈ A, ∃ y ∈ A, Regular S p x y := by
    by_contra hn
    have sub : A ⊆ Votes.miss S A p := fun x hx =>
      mem_filter.mpr ⟨hx,fun hy => hn ⟨x,hx,hy⟩⟩
    have h := Votes.miss_le hS hpa
    rw [card_sdiff_of_subset hS] at h
    have := card_le_card sub
    have := C.large
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := hex
  have ht : SubAddClosed B := by
    intro u hu v hv w hw
    rw [mem,show u-v+w-g p = (u-g p)-(v-g p)+(w-g p) by abel]
    exact C.group.add_mem (C.group.sub_mem ((mem _).mp hu) ((mem _).mp hv)) ((mem _).mp hw)
  have onB {x : Point} (h : x ∈ A) : g x ∈ B :=
    (mem_filter.mp (show x ∈ retained W g B by rwa [← hret])).2
  apply ht.completionClosed_of_one (onB hpa) (onB hx)
  rw [(C.model.rule hp (hA hx) (hA hy) hxy.pq hxy.pr.symm hxy.qr.symm).mp hxy.col]
  exact onB hy

theorem exact_coset (C : Chart S W κ g) (hx : ExteriorControl S W κ g)
    (h₂ : ∀ B : Finset G, ∀ t : G, (B.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ B : Finset G, (flexes κ B).card ≤ 3) :
    W = S ∧ CompletionClosed κ (S.image g) := by
  obtain ⟨B,hc,ha,hr⟩ := saturated C
  have h := penalty C.model C.sub hx hc (h₂ B) (h₃ B)
  have hle := card_le_card (show W.image g ∩ B ⊆ W.image g from inter_subset_left)
  rw [C.model.card_labels] at hle
  have hw := card_le_card C.sub
  have hn := C.large
  have hd := C.budget
  dsimp only at h
  obtain ⟨he,hh⟩ := no_edits (a := ((W.image g ∩ B).card : ℤ))
    (e := (S.card : ℤ) - (W.image g ∩ B).card) (r := (B \ W.image g).card)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : B ⊆ W.image g := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hcard : (W.image g ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have hB := eq_of_subset_of_card_le hsub (by rw [C.model.card_labels]; omega)
  have hw' := eq_of_subset_of_card_le C.sub (by omega)
  exact ⟨hw',by rwa [← hw',← hB]⟩

#print axioms saturated
#print axioms exact_coset
end Orchard.RealRows.Rigidity
