import research.translation.CosetRigidity

/-!
Exact classification at the linear defect budget. The subgroup lives
in the smooth REAL PROJECTIVE point group of a line-free full cubic.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Rigidity
open Translations ProjectiveCubic

variable {S : Finset Point} {C : Curve}

-- The coset must be closed under the third intersection, including
-- repeated arguments. An arbitrary translate need not have this property.
def Complete (S : Finset Point) (C : Curve) (o : Pt C) : Prop :=
  letI := asGroup o (medial C)
  smoothSet S C.F = S ∧ CompletionClosed (star o o) (S.image (label o))

theorem from_support (o : Pt C) (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card)
    (he : (S \ smoothSet S C.F).card ≤ 107) : Complete S C o := by
  let _ := asGroup o (medial C)
  have ch : Chart S (smoothSet S C.F) (star o o) (label o) :=
    ⟨group_model o (medial C) S,smoothSet_subset _ _,hn,he,hd⟩
  exact exact_coset ch (exterior_control o (medial C) S)
    (twice_le_four o (medial C)) (flexes_le_three o (medial C))

theorem strong_orchard (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ C : Curve, ∃ o : Pt C, Complete S C o := by
  obtain ⟨p,d,hs,_,ho,_⟩ := Projection.common_core hn hd
  obtain ⟨C,o,hc⟩ := hs.cover (Gluing.terminal hs)
  exact ⟨C,o,from_support o hn hd
    ((card_le_card (sdiff_subset_sdiff (Subset.refl S) hc)).trans ho)⟩

theorem Complete.count {o : Pt C} (h : Complete S C o) :
    letI := asGroup o (medial C)
    defects S + (flexes (star o o) (S.image (label o))).card = S.card := by
  let _ := asGroup o (medial C)
  obtain ⟨hw,hc⟩ := h
  have hm : GroupModel S (star o o) (label o) := by
    have he := group_model o (medial C) S
    rw [hw] at he
    exact he
  have hsum := hc.card_completionPairs
  rw [← hm.count,hm.card_labels] at hsum
  have he := pair_equation S
  rw [Nat.mul_sub_one] at he
  have := Nat.le_mul_self S.card
  omega

theorem classification (hn : 1800 ≤ S.card) :
    defects S ≤ S.card ↔ ∃ C : Curve, ∃ o : Pt C, Complete S C o := by
  refine ⟨strong_orchard hn,?_⟩
  rintro ⟨C,o,h⟩
  have he := h.count
  omega

theorem complete_coset (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ C : Curve, ∃ o : Pt C,
      letI := asGroup o (medial C)
      smoothSet S C.F = S ∧ ∃ (p : Pt C) (K : AddSubgroup (Pt C)) (_ : Fintype K),
        Nat.card K = S.card ∧ star o o - (p+p) - p ∈ K ∧
        S.image (label o) = univ.image (fun h : K => (h : Pt C) + p) := by
  obtain ⟨C,o,hw,hc⟩ := strong_orchard hn hd
  let _ := asGroup o (medial C)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨K,hi,k,hk,he⟩ := hc.recenter (mem_image_of_mem (label o) hx)
  refine ⟨C,o,hw,_,K,hi,?_,hk ▸ k.property,he⟩
  have hm : GroupModel S (star o o) (label o) := by
    have h := group_model o (medial C) S
    rw [hw] at h
    exact h
  have hcard := hm.card_labels
  rw [he,card_image_of_injective _ (fun _ _ h => Subtype.ext (add_right_cancel h)),
    card_univ] at hcard
  rwa [Nat.card_eq_fintype_card]

theorem defect_values (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    (3 ∣ S.card ∧ (defects S = S.card ∨ defects S + 3 = S.card)) ∨
    (¬3 ∣ S.card ∧ defects S + 1 = S.card) := by
  obtain ⟨C,o,h⟩ := strong_orchard hn hd
  let _ := asGroup o (medial C)
  have h₁ := h.count
  have h₂ := flexes_le_three o (medial C) (S.image (label o))
  have he := int_pair_equation S
  have hf := six_formula S.card
  have hd' : 6*(triples S:ℤ) + 2*(defects S:ℤ) = (S.card:ℤ)*((S.card:ℤ)-1) := by
    unfold defects
    push_cast
    exact he
  rw [mul_sub,mul_one] at hd'
  split at hf <;> omega

#print axioms strong_orchard
#print axioms classification
#print axioms complete_coset
#print axioms defect_values
end Orchard.RealRows.Rigidity
