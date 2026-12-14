import Orchard.ArcCharge

/-!
# Common partners of two endpoint pivots

Besides the two missing rows, the first estimate loses at most
three points for each omitted label. Once a common partner is
known, the omitted completions under the two pivots are disjoint.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ a b c x y z : G} {A U I O : Finset G}

def arcRefl (κ a x : G) := κ - (a+x)

omit [DecidableEq G] in
@[simp] theorem arcRefl_refl (κ a x : G) :
    arcRefl κ a (arcRefl κ a x) = x := by unfold arcRefl; abel

omit [DecidableEq G] in
theorem arcRefl_inj (κ a : G) : Function.Injective (arcRefl κ a) :=
  (show Function.Involutive (arcRefl κ a) from arcRefl_refl κ a).injective

omit [DecidableEq G] in
theorem arcRefl_eq (κ a x : G) : a+x+arcRefl κ a x = κ := by unfold arcRefl; abel

def arcCommon (κ : G) (I : Finset G) (a b : G) :=
  I.filter fun x => arcRefl κ a x ∈ I ∧ arcRefl κ b x ∈ I

def arcEscape (κ : G) (I O : Finset G) (a : G) :=
  O.filter fun x => arcRefl κ a x ∈ I

@[simp] theorem mem_arcCommon : x ∈ arcCommon κ I a b ↔
    x ∈ I ∧ arcRefl κ a x ∈ I ∧ arcRefl κ b x ∈ I := mem_filter

@[simp] theorem mem_arcEscape : x ∈ arcEscape κ I O a ↔
    x ∈ O ∧ arcRefl κ a x ∈ I := mem_filter

theorem arcCommon_bound (κ : G) (A I : Finset G) (a b : G) :
    A.card ≤ (missingRow κ A a).card + (missingRow κ A b).card +
      ((A \ I).card + (arcCommon κ I a b).card) +
      ((arcEscape κ I (A \ I) a).card + (arcEscape κ I (A \ I) b).card) := by
  let O := A \ I
  let E := fun u => (arcEscape κ I O u).image (arcRefl κ u)
  have ht (x u : G) (hx : x ∈ A) (hi : x ∈ I) (he : x ∉ missingRow κ A u) :
      x ∉ E u → arcRefl κ u x ∈ I := by
    intro hn
    by_contra hp
    have hu : arcRefl κ u x ∈ A := by
      by_contra hz
      exact he (mem_filter.mpr ⟨hx,hz⟩)
    exact hn (mem_image.mpr ⟨_,mem_arcEscape.mpr
      ⟨mem_sdiff.mpr ⟨hu,hp⟩,by rwa [arcRefl_refl]⟩,arcRefl_refl κ u x⟩)
  have hs : A ⊆ (missingRow κ A a ∪ missingRow κ A b) ∪ (O ∪ arcCommon κ I a b) ∪
      (E a ∪ E b) := by
    intro x hx
    simp only [mem_union]
    by_cases h₁ : x ∈ missingRow κ A a ∪ missingRow κ A b
    · exact .inl (.inl (mem_union.mp h₁))
    by_cases h₂ : x ∈ E a ∪ E b
    · exact .inr (mem_union.mp h₂)
    refine .inl (.inr ?_)
    by_cases hi : x ∈ I
    · exact .inr (mem_arcCommon.mpr ⟨hi,
        ht _ _ hx hi (fun hm => h₁ (mem_union_left _ hm)) (fun hm => h₂ (mem_union_left _ hm)),
        ht _ _ hx hi (fun hm => h₁ (mem_union_right _ hm)) (fun hm => h₂ (mem_union_right _ hm))⟩)
    exact .inl (mem_sdiff.mpr ⟨hx,hi⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))))

variable {w : OrchardFibre.Frame} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h

theorem reverse (hx : x ∈ arcCommon κ (arcInside U ψ a b) a b) :
    ψ (arcRefl κ b x) = ψ a ∧ ψ (arcRefl κ a x) = ψ b := by
  obtain ⟨_,ha,hb⟩ := mem_arcCommon.mp hx
  exact h.endpoint_pair hb ha (by unfold arcRefl; abel)

theorem common_label (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (he : x+y+z=κ) :
    unitAngle (ψ x+ψ y+ψ z) = unitAngle (ψ a+ψ b+ψ c) := by
  obtain ⟨_,_,hf,_⟩ := h.phase_product
  have hc' := h.reverse hc
  obtain ⟨hc,ha,_⟩ := mem_arcCommon.mp hc
  have hh := hf _ (h.pivots h.left) _ (mem_arcInside.mp hc).1 _
    (mem_arcInside.mp ha).1 (arcRefl_eq κ a c)
  rw [hc'.2,add_right_comm] at hh
  exact (hf _ hx _ hy _ hz he).trans hh.symm

theorem two_endpoints (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (he : x+y+z=κ)
    (hxy : ψ x+ψ y=ψ a+ψ b) : ψ z = ψ c := by
  have ht := h.common_label hc hx hy hz he
  rw [hxy,unitAngle_add,unitAngle_add (ψ a+ψ b)] at ht
  exact h.phase_injective _ _ (mul_left_cancel₀ (Complex.exp_ne_zero _) ht)

theorem escape_disjoint (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b) :
    let I := arcInside U ψ a b
    Disjoint (arcEscape κ I (A \ I) a) (arcEscape κ I (A \ I) b) := by
  intro I
  refine disjoint_left.mpr ?_
  intro x ha hb
  obtain ⟨ho,ha⟩ := mem_arcEscape.mp ha
  have hb := (mem_arcEscape.mp hb).2
  have he := h.endpoint_pair hb ha (by unfold arcRefl; abel)
  obtain ⟨hx,hn⟩ := mem_sdiff.mp ho
  have hu := h.pivots h.left
  have hv := (mem_arcInside.mp ha).1
  have hs : a + arcRefl κ a x + x = κ := by unfold arcRefl; abel
  have hx' := h.closed _ hu _ hv _ hx hs
  have ht := h.two_endpoints hc hu hv hx' hs (by rw [he.2])
  exact hn (mem_arcInside.mpr ⟨hx',ht.symm ▸ (mem_arcInside.mp (mem_arcCommon.mp hc).1).2⟩)

include hb

theorem common_count
    (hsize : let s := ((A \ arcInside U ψ a b).card:ℤ)
      s < w.common s (arcPrice w κ A a b)) :
    let I := arcInside U ψ a b
    (arcCommon κ I a b).Nonempty ∧
    w.common (A \ I).card (arcPrice w κ A a b) ≤ ((arcCommon κ I a b).card:ℤ) := by
  intro I
  let O := A \ I
  let X := arcEscape κ I O a
  let Y := arcEscape κ I O b
  have hx : X ⊆ O := filter_subset _ _
  have hy : Y ⊆ O := filter_subset _ _
  have hh := arcCommon_bound κ A I a b
  have hm := hb.size
  have hl := h.losses
  have h₁ := card_le_card hx
  have h₂ := card_le_card hy
  change ((O.card:ℤ) < w.common O.card (arcPrice w κ A a b)) at hsize
  change A.card ≤ _ + (O.card + (arcCommon κ I a b).card) + (X.card+Y.card) at hh
  unfold OrchardFibre.Frame.common at hsize ⊢
  have hp : (arcCommon κ I a b).Nonempty := card_pos.mp (by omega)
  refine ⟨hp,?_⟩
  obtain ⟨c,hc⟩ := hp
  have hs := card_le_card (union_subset hx hy)
  rw [card_union_of_disjoint (h.escape_disjoint hc)] at hs
  change X.card + Y.card ≤ O.card at hs
  change w.m-2*(w.c+arcPrice w κ A a b)-2*(O.card:ℤ) ≤ _
  omega

theorem named_sizes
    (hsize : let s := ((A \ arcInside U ψ a b).card:ℤ)
      s < w.common s (arcPrice w κ A a b)) :
    let I := arcInside U ψ a b
    let s := ((A \ I).card:ℤ)
    let q := arcPrice w κ A a b
    ∃ c ∈ arcCommon κ I a b, w.size s q ≤ ((arcFibre U ψ a).card:ℤ) ∧
      w.size s q ≤ ((arcFibre U ψ b).card:ℤ) ∧
      w.common s q ≤ ((arcFibre U ψ c).card:ℤ) := by
  intro I s q
  obtain ⟨⟨c,hc⟩,hl⟩ := h.common_count hb hsize
  have h₁ := h.initial_size hb
  refine ⟨c,hc,max_le h₁.1 (hl.trans (Int.ofNat_le.mpr ?_)),
    max_le h₁.2 (hl.trans (Int.ofNat_le.mpr ?_)), hl.trans (Int.ofNat_le.mpr ?_)⟩
  · apply card_le_card_of_injOn (arcRefl κ b) _ (arcRefl_inj κ b).injOn
    intro x hx
    exact mem_arcFibre.mpr
      ⟨(mem_arcInside.mp (mem_arcCommon.mp hx).2.2).1,(h.reverse hx).1⟩
  · apply card_le_card_of_injOn (arcRefl κ a) _ (arcRefl_inj κ a).injOn
    intro x hx
    exact mem_arcFibre.mpr
      ⟨(mem_arcInside.mp (mem_arcCommon.mp hx).2.1).1,(h.reverse hx).2⟩
  apply card_le_card
  intro x hx
  have he := h.reverse hx
  obtain ⟨hx,ha,_⟩ := mem_arcCommon.mp hx
  have hu := (mem_arcInside.mp hx).1
  exact mem_arcFibre.mpr ⟨hu,h.two_endpoints hc (h.pivots h.left)
    (mem_arcInside.mp ha).1 hu (by unfold arcRefl; abel) (by rw [he.2])⟩

end ArcWindow
end Orchard

#print axioms Orchard.arcCommon_bound
#print axioms Orchard.ArcWindow.common_label
#print axioms Orchard.ArcWindow.escape_disjoint
#print axioms Orchard.ArcWindow.common_count
#print axioms Orchard.ArcWindow.named_sizes
