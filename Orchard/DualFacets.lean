import Orchard.DualSides

/-!
# Supporting inequalities of a chamber

The side inequalities define the whole closed cone. For a minimal
defining subsystem, each necessary inequality can be made an equality
while all other inequalities are strict. This argument also treats
redundancies caused by many concurrent lines.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def Defines (S A T : Finset Point) : Prop := T ⊆ S ∧ ∀ x, Weak T A x → Weak S A x

def Essential (S A T : Finset Point) : Prop :=
  Defines S A T ∧ ∀ p ∈ T, ¬ Defines S A (T.erase p)

variable {S A T : Finset Point} {p q : Point} {x y : V}

theorem essential_exists (S A : Finset Point) : ∃ T, Essential S A T := by
  let F := S.powerset.filter (Defines S A)
  have hs : S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, Subset.rfl, fun _ h => h⟩
  obtain ⟨T,ht,hmin⟩ := F.exists_min_image Finset.card ⟨S,hs⟩
  refine ⟨T,(mem_filter.mp ht).2,?_⟩
  intro p hp h
  have he : T.erase p ∈ F := mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  exact (hmin _ he).not_gt (card_erase_lt_of_mem hp)

theorem Essential.outside (h : Essential S A T) (hp : p ∈ T) :
    ∃ y, Weak (T.erase p) A y ∧ signed A p y < 0 := by
  by_contra! hn
  apply h.2 p hp
  refine ⟨(erase_subset _ _).trans h.1.1,?_⟩
  intro y hy
  apply h.1.2 y
  intro q hq
  by_cases he : q = p
  · subst q
    exact hn y hy
  exact hy q (mem_erase.mpr ⟨he,hq⟩)

theorem Essential.witness (h : Essential S A T) (hp : p ∈ T) (hx : Strict S A x) :
    ∃ z, val p z = 0 ∧ Strict (T.erase p) A z := by
  obtain ⟨y, hy, hn⟩ := h.outside hp
  have hx' := hx p (h.1.1 hp)
  refine ⟨mix x y (-signed A p y) (signed A p x), (signed_zero (A := A)).mp ?_, ?_⟩
  · rw [signed_mix]
    ring1
  · intro q hq
    rw [signed_mix]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hn)
      (hx q (h.1.1 (mem_erase.mp hq).2))) (mul_nonneg hx'.le (hy q hq))

theorem weak_of_single (hp : val p x = 0) (hs : Strict (T.erase p) A x) : Weak T A x := by
  intro q hq
  by_cases he : q = p
  · subst q
    exact (signed_zero.mpr hp).ge
  exact (hs q (mem_erase.mpr ⟨he,hq⟩)).le

theorem negative_along (A : Finset Point) (hne : q ≠ p) :
    ∃ v : V, val p v = 0 ∧ signed A q v < 0 := by
  obtain ⟨v,hv,hn⟩ := transverse_singleton hne
  have h := on_singleton.mp hv
  rcases lt_or_gt_of_ne (signed_ne.mpr hn : signed A q v ≠ 0) with he | he
  · exact ⟨v,h,he⟩
  · refine ⟨opposite v, by rw [val_opposite,h,neg_zero], ?_⟩
    simpa only [opposite, signed_mix, zero_mul, neg_one_mul, zero_add, neg_lt_zero] using he

theorem Defines.lift (h : Defines S A T) (hp : val p x = 0)
    (hs : Strict (T.erase p) A x) : Strict (S.erase p) A x := by
  intro q hq
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hw := h.2 x (weak_of_single hp hs) q hq
  apply lt_of_le_of_ne hw
  intro he
  obtain ⟨v, hv, hn⟩ := negative_along A hne
  obtain ⟨t, ht⟩ := hs.move v
  have hp' : val p (mix x v t 1) = 0 := by rw [val_mix,hp,hv,mul_zero,mul_zero,zero_add]
  have hw' := h.2 _ (weak_of_single hp' ht) q hq
  rw [signed_mix, ← he,mul_zero,one_mul,zero_add] at hw'
  exact hn.not_ge hw'

theorem Essential.subset_sides (h : Essential S A T) (ha : A ∈ chambers S) :
    T ⊆ sides S A := by
  obtain ⟨ha,x,hx⟩ := mem_chambers.mp ha
  intro p hp
  obtain ⟨z,hz,hs⟩ := h.witness hp hx
  exact (mem_sides ha (h.1.1 hp)).mpr ⟨z,hz,h.1.lift hz hs⟩

theorem defines_sides (ha : A ∈ chambers S) : Defines S A (sides S A) := by
  obtain ⟨T,ht⟩ := essential_exists S A
  exact ⟨sides_subset _ _,fun x hx => ht.1.2 x (fun p hp => hx p (ht.subset_sides ha hp))⟩

theorem Defines.on (h : Defines S A T) (hx : On T x) : On S x := by
  have hw : Weak T A x := fun p hp => (signed_zero.mpr (hx p hp)).ge
  have hw' : Weak T A (opposite x) := fun p hp => (signed_zero.mpr
    (by rw [val_opposite,hx p hp,neg_zero])).ge
  intro p hp
  have h₁ := h.2 x hw p hp
  have h₂ := h.2 (opposite x) hw' p hp
  rw [opposite,signed_mix,zero_mul,neg_one_mul,zero_add,neg_nonneg] at h₂
  exact signed_zero.mp (le_antisymm h₂ h₁)

theorem three_sides (ha : A ∈ chambers S) {a b r : Point}
    (ha' : a ∈ S) (hb : b ∈ S) (hr : r ∈ S) (hab : a ≠ b) (hout : r ∉ line a b) :
    3 ≤ (sides S A).card := by
  have hn : 1 < S.card := one_lt_card.mpr ⟨a,ha',b,hb,hab⟩
  by_contra! h
  obtain ⟨U,hsub,_,hc⟩ := exists_subsuperset_card_eq (sides_subset S A)
    (by omega : (sides S A).card ≤ 2) hn
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hon := (defines_sides ha).on ((cross_on p q).mono hsub)
  have he := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩
    (cross_zero.mp (hon a ha')) (cross_zero.mp (hon b hb)) hab
  exact hout (he ▸ cross_zero.mp (hon r hr))

end Orchard.Dual

#print axioms Orchard.Dual.defines_sides
#print axioms Orchard.Dual.three_sides
