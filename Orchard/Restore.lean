import Orchard.EditFamily
import Orchard.GroupBudget
import Orchard.SmallUpper

/-!
# Restoring the omitted real points

A closed set of labels gives a retained set of actual points. Restore
the other labelled points first. No line through one of them can contain
a pair from the retained set. Then restore the unlabelled points, paying
at most once for each missing label and at most six exceptional lines
per exterior point, in addition to the pairs among restored points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def retained (W : Finset Point) (g : Point → G) (C : Finset G) : Finset Point :=
  W.filter fun p => g p ∈ C

/-- Except for at most six lines through E, the completion label of a
    secant is distinct from the two endpoints and determines its line. -/
def ExteriorControl (S W : Finset Point) (κ : G) (g : Point → G) : Prop :=
  ∀ E ∈ S \ W, ∃ T : Finset (Set Point), T.card ≤ 6 ∧ ∃ f : G → Set Point,
    ∀ p ∈ W, ∀ q ∈ W, p ≠ q → E ∈ line p q → line p q ∈ T ∨
      (κ - (g p + g q) ≠ g p ∧ κ - (g p + g q) ≠ g q ∧
       line p q = f (κ - (g p + g q)))

variable {S W : Finset Point} {p q r E : Point} {κ : G} {g : Point → G} {C : Finset G}

omit [AddCommGroup G] in
theorem retained_subset (W : Finset Point) (g : Point → G) (C : Finset G) :
    retained W g C ⊆ W := filter_subset _ _

omit [AddCommGroup G] in
theorem image_retained (W : Finset Point) (g : Point → G) (C : Finset G) :
    (retained W g C).image g = W.image g ∩ C := by
  ext x
  simp only [retained, mem_image, mem_filter, mem_inter]
  constructor
  · rintro ⟨p, ⟨hp, he⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, he⟩
  · rintro ⟨⟨p,hp,rfl⟩, he⟩
    exact ⟨p, ⟨hp,he⟩, rfl⟩

namespace GroupModel

variable (h : GroupModel W κ g)
include h

theorem card_outliers (C : Finset G) :
    (W \ retained W g C).card = (W.image g \ C).card := by
  have hd := card_sdiff_add_card_eq_card (retained_subset W g C)
  have ha := card_sdiff_add_card_inter (W.image g) C
  have hc := (h.restrict (retained_subset W g C)).card_labels
  rw [image_retained] at hc
  rw [h.card_labels, hc] at ha
  omega

theorem outlier_lines (hc : CompletionClosed κ C) (he : E ∈ W \ retained W g C) :
    incidentLines (retained W g C) E 2 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨⟨hl, hn⟩, hel⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn (retained W g C) l).card by omega)
  obtain ⟨hp, hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hq, hql⟩ := mem_pointsOn.mp hq
  obtain ⟨hw, hout⟩ := mem_sdiff.mp he
  have hne : E ≠ p := fun he => hout (he.symm ▸ hp)
  have hne' : E ≠ q := fun he => hout (he.symm ▸ hq)
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  obtain ⟨hq,hqc⟩ := mem_filter.mp hq
  rw [line_unique hl hpl hql hpq] at hel
  have heq := (h.rule hp hq hw hpq hne hne').mp hel
  exact hout (mem_filter.mpr ⟨hw, heq ▸ hc _ hpc _ hqc⟩)

theorem exterior_lines (hc : CompletionClosed κ C) (hx : ExteriorControl S W κ g)
    (he : E ∈ S \ W) :
    (incidentLines (retained W g C) E 2).card ≤ 6 + (C \ W.image g).card := by
  obtain ⟨T, ht, f, hf⟩ := hx E he
  have hs : incidentLines (retained W g C) E 2 ⊆ T ∪ (C \ W.image g).image f := by
    intro l hl
    obtain ⟨⟨hl, hn⟩, hel⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hl
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp
      (show 1 < (pointsOn (retained W g C) l).card by omega)
    obtain ⟨hp, hpl⟩ := mem_pointsOn.mp hp
    obtain ⟨hq, hql⟩ := mem_pointsOn.mp hq
    have heq := line_unique hl hpl hql hpq
    rw [heq] at hel hn ⊢
    obtain ⟨hpw,hpc⟩ := mem_filter.mp hp
    obtain ⟨hqw,hqc⟩ := mem_filter.mp hq
    rcases hf p hpw q hqw hpq hel with hh | ⟨hnp,hnq,he'⟩
    · exact mem_union_left _ hh
    have hm := hc _ hpc _ hqc
    have hmiss : κ - (g p + g q) ∉ W.image g := by
      intro hw
      have hc' := (h.restrict (retained_subset W g C)).triple_iff hp hq hpq
      rw [image_retained] at hc'
      have hl' := hc'.mpr (mem_completionPairs.mpr
        ⟨mem_inter.mpr ⟨mem_image_of_mem _ hpw, hpc⟩,
         mem_inter.mpr ⟨mem_image_of_mem _ hqw, hqc⟩, mem_inter.mpr ⟨hw,hm⟩,
         fun eq => hpq (h.inj hpw hqw eq), hnp, hnq⟩)
      have := (mem_tripleLines.mp hl').2
      omega
    exact mem_union_right _ (mem_image.mpr
      ⟨_, mem_sdiff.mpr ⟨hm,hmiss⟩, he'.symm⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ht card_image_le))

omit h in
private theorem restore_arithmetic {x y a k b e : ℕ}
    (h₁ : x ≤ y + e * 0 + e.choose 2)
    (h₂ : a ≤ x + k * (b + e) + k.choose 2) :
    6 * a ≤ 6 * y + 6*k*b + 3*(k+e)*(k+e-1) := by
  have h₃ : (k+e)*(k+e-1) = 2 * (k.choose 2 + k*e + e.choose 2) := by
    rw [Nat.mul_add, Nat.mul_add, twice_choose_two, twice_choose_two]
    have h₀ (m : ℕ) : m * (m-1) + m = m*m := by
      cases m with
      | zero => rfl
      | succ m => rw [Nat.add_sub_cancel, ← Nat.mul_succ]
    refine Nat.add_right_cancel (m := k+e) ?_
    rw [h₀ (k+e)]
    have hk := h₀ k
    have he := h₀ e
    rw [show (k+e)*(k+e) = k*k + 2*(k*e) + e*e by ring, ← hk, ← he]
    ring
  rw [Nat.mul_assoc 3, h₃, Nat.mul_assoc 6]
  rw [Nat.mul_add] at h₂
  omega

theorem capacity (hs : W ⊆ S) (hc : CompletionClosed κ C) (hx : ExteriorControl S W κ g) :
    6 * triples S ≤ (completionPairs κ (W.image g ∩ C)).card +
      6*(S \ W).card*(6+(C \ W.image g).card) +
      3*((S \ W).card+(W.image g \ C).card)*((S \ W).card+(W.image g \ C).card-1) := by
  let B := retained W g C
  have hb : B ⊆ W := retained_subset W g C
  have hd : Disjoint (W \ B) B := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂
  have hu : B ∪ (W \ B) = W := union_sdiff_of_subset hb
  have h₁ := triples_union_le (cap := 0) hd (fun E he => by
    rw [show incidentLines B E 2 = ∅ from h.outlier_lines hc he, card_empty])
  rw [hu] at h₁
  have hext (E : Point) (he : E ∈ S \ W) :
      (incidentLines W E 2).card ≤ 6 + (C \ W.image g).card + (W \ B).card := by
    have hne : E ∉ W \ B := fun hh => (mem_sdiff.mp he).2 (mem_sdiff.mp hh).1
    have hh := (incident_union_bounds hd hne (by decide : 2 ≤ 2)).1
    rw [hu] at hh
    exact hh.trans (Nat.add_le_add_right (h.exterior_lines hc hx he) _)
  have hd' : Disjoint (S \ W) W := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂
  have h₂ := triples_union_le hd' hext
  rw [union_sdiff_of_subset hs] at h₂
  have hr := restore_arithmetic h₁ h₂
  have hcount := (h.restrict hb).count
  unfold B at hcount hr
  rw [image_retained] at hcount
  rw [h.card_outliers, hcount] at hr
  exact hr


/-- The real small-complement bound under explicit label, projection
    and multiplication-fibre conditions. The defect graph and the
    coset used to pay for the insertions are both derived here. -/
theorem small_upper (hs : W ⊆ S) (hx : ExteriorControl S W κ g)
    (hsz : OrchardLosses.Small W.card (S \ W).card)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    triples S ≤ formula S.card := by
  by_contra! hv
  rw [← h.card_labels] at hsz
  obtain ⟨C, hc, ht⟩ := (h.smooth_budget hs hv).small_capacity_lt hsz h₂ h₃
  have ha := (h.capacity hs hc hx).trans_lt ht
  rw [h.card_labels, Nat.add_comm W.card, card_sdiff_add_card_eq_card hs] at ha
  omega

end GroupModel
end Orchard

#print axioms Orchard.GroupModel.outlier_lines
#print axioms Orchard.GroupModel.exterior_lines
#print axioms Orchard.GroupModel.capacity
#print axioms Orchard.GroupModel.small_upper
