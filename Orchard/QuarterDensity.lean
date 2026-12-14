import Orchard.QuarterEnergy

/-!
# Energy and density of a low-loss coset

The energy witnesses come from the actual retained set and its
completion failures. The arithmetic of the quarter-size argument
can therefore use both estimates even when the coset has no holes.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {A : Finset G}
  {M k : ℕ} {D : Finset (G × G)}

/-- The energy estimates with all counts given by finite sets. -/
theorem TranslationGap.energy_bounds (h : TranslationGap A M) {p : G}
    (hc : CompletionClosed κ (shortCoset A M p)) :
    let C := shortCoset A M p
    let B := A ∩ C
    let u := (B.card : ℤ)
    let r := ((C \ A).card : ℤ)
    let d := ((missingPairs κ B).card : ℤ)
    let e := (B.addEnergy B : ℤ)
    u*r ≤ M*(u+r) ∧ r*(u*u-d)*(u*u-d)+u*d*d ≤ u*r*e ∧ e ≤ u*u*u-u*r*(u-M) := by
  intro C B u r d e
  have hn : (C.card : ℤ) = u + r := by
    have ht := card_sdiff_add_card_inter C A
    rw [inter_comm] at ht
    unfold u B r
    omega
  have ha : u*r ≤ (C.card : ℤ) * M := by
    unfold u B C r
    exact_mod_cast h.card_holes p
  rw [hn, mul_comm _ (M : ℤ)] at ha
  have hl := hc.energy_lower (B := B) inter_subset_right
  dsimp only [B, C] at hl
  rw [sdiff_inter_self_right] at hl
  have hd (x : G) (hx : x ∈ B) (y : G) (hy : y ∈ B) : x - y ∈ shortTranslations A M :=
    h.diff_mem (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hu := energy_upper hd (fun _ hg => h.lostBy_inter_le p hg)
  have he : ((shortTranslations A M).card : ℤ) - B.card = r := by
    rw [← card_shortCoset A M p]
    change (C.card : ℤ) - u = r
    omega
  dsimp only at hu
  rw [he] at hu
  exact ⟨ha, hl, hu⟩

theorem TranslationGap.quarter_energy (h : TranslationGap A M) {p : G}
    (hc : CompletionClosed κ (shortCoset A M p)) :
    let C := shortCoset A M p
    let B := A ∩ C
    OrchardQuarter.Energy B.card (C \ A).card (missingPairs κ B).card M := by
  intro C B
  let u := (B.card : ℤ)
  let r := ((C \ A).card : ℤ)
  let d := ((missingPairs κ B).card : ℤ)
  obtain ⟨_, hl, hu⟩ := h.energy_bounds hc
  have hle : r*(u*u-d)*(u*u-d)+u*d*d ≤ u*r*(u*u*u-u*r*(u-M)) :=
    hl.trans (mul_le_mul_of_nonneg_left hu (Int.mul_nonneg (by omega) (by omega)))
  change u*u*r*r*(u-M) ≤ 2*r*u*u*d-(u+r)*d*d
  rw [← sub_nonpos, show u*u*r*r*(u-M) - (2*r*u*u*d-(u+r)*d*d) =
    (r*(u*u-d)*(u*u-d)+u*d*d) - u*r*(u*u*u-u*r*(u-M)) by ring]
  exact sub_nonpos.mpr hle

/-- The quarter-size density inequality uses the actual number of failures
inside the retained part, after charging both cross rectangles. -/
theorem SmoothBudget.quarter_density (h : SmoothBudget κ A k D)
    (hr : OrchardQuarter.Region A.card k) {p : G}
    (hc : CompletionClosed κ (shortCoset A ((A.card - 8) / 2) p))
    (he : (A \ shortCoset A ((A.card - 8) / 2) p).card ≤ 2) :
    let C := shortCoset A ((A.card - 8) / 2) p
    7 * ((A ∩ C).card * (C \ A).card) ≤ 20 * (missingPairs κ (A ∩ C)).card := by
  intro C
  have hm := hr.1
  have hs := card_sdiff_add_card_inter A C
  change (A \ C).card ≤ 2 at he
  have hd := (h.quarter_subgroup hr).quarter_energy hc
  have hn := (h.hole_inequalities hc).1
  change OrchardQuarter.Energy (A ∩ C).card (C \ A).card
    (missingPairs κ (A ∩ C)).card ((A.card - 8) / 2 : ℕ) at hd
  have ht := OrchardQuarter.density (u := (A ∩ C).card) (r := (C \ A).card)
    (D := (missingPairs κ (A ∩ C)).card) (by omega) (by omega) (by omega) (by omega) hn hd
  exact_mod_cast ht

/-- Positive margin from deletion and insertion for few outsiders,
or from restoring the holes for many outsiders. -/
theorem SmoothBudget.quarter_margins (h : SmoothBudget κ A k D)
    (hr : OrchardQuarter.Region A.card k) :
    ∃ C : Finset G, CompletionClosed κ C ∧ (A \ C).card ≤ 2 ∧
      let u := ((A ∩ C).card : ℤ)
      let r := ((C \ A).card : ℤ)
      let l := (k : ℤ) + (A \ C).card
      let d := ((missingPairs κ (A ∩ C)).card : ℤ)
      (l ≤ 11 ∧ 0 < OrchardQuarter.insert u l r) ∨
      (12 ≤ l ∧ 0 < OrchardQuarter.restore u l r d) := by
  obtain ⟨p, _, hc, he⟩ := h.quarter_coset hr
  let C := shortCoset A ((A.card - 8) / 2) p
  refine ⟨C, hc, he, ?_⟩
  intro u r l d
  have hd : 7 * (u * r) ≤ 20 * d := by
    unfold u r d C
    exact_mod_cast h.quarter_density hr hc he
  have hu : u = (A.card : ℤ) - (A \ C).card := by
    have := card_sdiff_add_card_inter A C
    unfold u
    omega
  have hh : d + 2 * (A \ C).card * (u - (A \ C).card) ≤ OrchardQuarter.cap A.card k :=
    (hc.missingPairs_ge_cross A).trans h.missingPairs_le
  obtain ⟨hu', hl', hB, hD⟩ := OrchardQuarter.trim hr hu (by omega)
    (show ((A \ C).card : ℤ) ≤ 2 from by exact_mod_cast he) hh
  have hr' : 0 ≤ r := by unfold r; omega
  by_cases hf : l ≤ 11
  · have hl : 1 ≤ l := by have := hr.2.1; unfold l; omega
    exact .inl ⟨hf, OrchardQuarter.few hu' hl hf hr' (h.hole_inequalities hc).1 hD hd⟩
  · exact .inr ⟨by omega, OrchardQuarter.many hu' (by omega : 12 ≤ l) hl' hr' hB hd⟩

end Orchard

#print axioms Orchard.TranslationGap.energy_bounds
#print axioms Orchard.TranslationGap.quarter_energy
#print axioms Orchard.SmoothBudget.quarter_density
#print axioms Orchard.SmoothBudget.quarter_margins
