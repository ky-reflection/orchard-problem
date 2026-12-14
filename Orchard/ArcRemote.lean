import Orchard.ArcWindow

/-!
# Incidences of low-loss translations

Two endpoints can be lost at every deleted point. If a translation
has no representation internal to the retained set, a pair of
incidences at the same exterior point must lie in a designated
exceptional set. These two counts give the integer midpoint test.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A I J : Finset G} {g : G}

/-- Deleting one original can remove at most two directed representations. -/
theorem rep_lower (A I : Finset G) (g : G) :
    (arcSources A g).card ≤ (arcSources I g).card + 2 * (A \ I).card := by
  let E := A \ I
  let F := E.image fun x => x-g
  have hs : arcSources A g ⊆ arcSources I g ∪ (E ∪ F) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_arcSources.mp hx
    by_cases h₁ : x ∈ I
    · by_cases h₂ : x+g ∈ I
      · exact mem_union_left _ (mem_arcSources.mpr ⟨h₁,h₂⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨x+g,mem_sdiff.mpr ⟨hy,h₂⟩,add_sub_cancel_right _ _⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,h₁⟩))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have hu := card_union_le E F
  have hf : F.card ≤ E.card := card_image_le
  change _ ≤ _ + 2 * E.card
  omega

theorem rep_upper (hno : ¬ (arcSources I g).Nonempty)
    (hd : ∀ x ∈ A \ I, x-g ∈ I → x+g ∈ I → x ∈ J) :
    2 * (arcSources A g).card ≤ 3 * (A \ I).card + J.card := by
  let X := arcSources A g
  let Y := X.image fun x => x+g
  let V := (X ∩ I).image fun x => x+g
  let W := (Y ∩ I).image fun y => y-g
  let E := A \ I
  have hx : X ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_arcSources.mp hx).2
  have hv (x : G) (hm : x ∈ V) : x ∈ E ∧ x-g ∈ I := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨hy,hi⟩ := mem_inter.mp hy
    exact ⟨mem_sdiff.mpr ⟨(mem_arcSources.mp hy).2,
      fun h => hno ⟨y,mem_arcSources.mpr ⟨hi,h⟩⟩⟩, by rwa [add_sub_cancel_right]⟩
  have hw (x : G) (hm : x ∈ W) : x ∈ E ∧ x+g ∈ I := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨hy,hi⟩ := mem_inter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [add_sub_cancel_right]
    exact ⟨mem_sdiff.mpr ⟨hx hz, fun h => hno ⟨z,mem_arcSources.mpr ⟨h,hi⟩⟩⟩,hi⟩
  have h₁ : V ∪ W ⊆ E := union_subset (fun _ hm => (hv _ hm).1) (fun _ hm => (hw _ hm).1)
  have h₂ : V ∩ W ⊆ J := by
    intro x hm
    obtain ⟨hv',hw'⟩ := mem_inter.mp hm
    exact hd x (hv _ hv').1 (hv _ hv').2 (hw _ hw').2
  have hinj : Function.Injective (fun x : G => x+g) := fun _ _ h => add_right_cancel h
  have h₃ : Y.card = X.card := card_image_of_injective _ hinj
  have h₄ : V.card = (X ∩ I).card := card_image_of_injective _ hinj
  have h₅ : W.card = (Y ∩ I).card := card_image_of_injective _ fun _ _ h => sub_left_inj.mp h
  have ha := card_sdiff_add_card_inter X I
  have hb := card_sdiff_add_card_inter Y I
  have hc := card_union_add_card_inter V W
  have h₆ := card_le_card h₁
  have h₇ := card_le_card h₂
  have h₈ : (X \ I).card ≤ E.card := card_le_card (sdiff_subset_sdiff hx (Subset.refl _))
  have h₉ : (Y \ I).card ≤ E.card := card_le_card (sdiff_subset_sdiff hy (Subset.refl _))
  change 2 * X.card ≤ 3 * E.card + J.card
  omega

variable {w : OrchardFibre.Frame} {κ a b : G} {U : Finset G} {ψ : G → ℝ}
  {k : ℕ} {D : Finset (G × G)} {degree : G → ℤ}

theorem ArcBudget.rep_count (h : ArcBudget w κ A k D degree)
    (hg : ((lostBy A g).card:ℤ) ≤ w.M) :
    w.a ≤ ((arcSources A g).card:ℤ) := by
  have := card_arcSources A g
  have := h.size
  unfold OrchardFibre.Frame.a
  omega

/-- Even if a single smooth point lies outside the generated coset, a
low-loss translation has a representation inside that coset. -/
theorem ArcWindow.translated (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
    (hg : ((lostBy A g).card:ℤ) ≤ w.M) {x : G} (hx : x ∈ A) (hy : x+g ∈ U) : x ∈ U := by
  have ha := hb.rep_count hg
  have hh := rep_lower A U g
  have := h.outliers
  have := h.ready.2.2.2.2.2.2.2.1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (arcSources U g).card by omega)
  obtain ⟨hz,hz'⟩ := mem_arcSources.mp hz
  exact h.ternary _ hy _ hz _ hz' x hx (by abel)

end Orchard

#print axioms Orchard.rep_lower
#print axioms Orchard.rep_upper
#print axioms Orchard.ArcBudget.rep_count
#print axioms Orchard.ArcWindow.translated
