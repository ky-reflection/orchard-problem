import research.translation.GapGeometry

/-!
Use translation loss to find a saturated coset before applying the
geometric penalty. This argument permits 2D ≤ 3n throughout.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Rigidity

variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ : G} {A : Finset G}

theorem few_missing (hm : GroupModel W κ g) (hw : W ⊆ S)
    (hn : 50000 ≤ S.card) (hd : 2*defects S ≤ 3*S.card) (ho : (S \ W).card ≤ 200) :
    (missingPairs κ (W.image g)).card ≤ 205*(W.image g).card := by
  have row (p : Point) (hp : p ∈ W) :
      (missingRow κ (W.image g) (g p)).card ≤ 201 + defectDegree S p := by
    have sub : missingRow κ (W.image g) (g p) ⊆ (Votes.miss S W p).image g := by
      intro y hy
      obtain ⟨hy,hout⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      rintro ⟨z,hz,hr⟩
      exact hout (mem_image.mpr ⟨z,hz,((hm.rule hp hx hz hr.pq hr.pr.symm hr.qr.symm).mp hr.col).symm⟩)
    have := (card_le_card sub).trans card_image_le
    have := Votes.miss_le hw hp
    omega
  rw [card_missingPairs_eq_sum,sum_image hm.inj,hm.card_labels]
  have := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul] at this
  have h := sum_le_sum_of_subset (f := defectDegree S) hw
  rw [sum_defectDegree] at h
  rw [card_sdiff_of_subset hw] at ho
  omega

theorem near_coset (hn : 49800 ≤ A.card)
    (hd : (missingPairs κ A).card ≤ 205*A.card) :
    ∃ B : Finset G, CompletionClosed κ B ∧
      (A \ B).card ≤ 250 ∧ (B \ A).card ≤ 300 := by
  have gap (h : G) : (lostBy A h).card ≤ 250 ∨ A.card ≤ (lostBy A h).card + 250 := by
    by_contra! hh
    have hi := translation_product_le_missingPairs κ A h
    have ht := mul_nonneg (show (0:ℤ) ≤ (lostBy A h).card - 250 by omega)
      (show (0:ℤ) ≤ (A.card:ℤ) - (lostBy A h).card - 250 by omega)
    have h₁ : (49800:ℤ) ≤ A.card := by omega
    have h₂ : ((missingPairs κ A).card:ℤ) ≤ 205 * A.card := by omega
    linarith only [hi,ht,h₁,h₂]
  have hg : TranslationGap A 250 := ⟨by omega,fun h _ => by have := gap h; omega⟩
  have hp : ∃ x ∈ A, (missingRow κ A x).card ≤ 205 := by
    by_contra! h
    have := card_missingPairs_ge_rows (κ := κ) (s := A) (Subset.refl A) (n := 206)
      (fun x hx => h x hx)
    omega
  obtain ⟨x,hx,hcost⟩ := hp
  let B := shortCoset A 250 x
  have ho : (A \ B).card ≤ 250 := by
    have he : (A \ B).card * (A.card - 455) ≤ (missingPairs κ A).card := by
      apply card_missingPairs_ge_rows sdiff_subset
      intro y hy
      have hne : ¬(lostBy A (y-x)).card ≤ 250 :=
        fun h => (mem_sdiff.mp hy).2 ((mem_shortCoset hg.small).mpr h)
      have := gap (y-x)
      have := card_lostBy_sub_le_rows κ A x y
      omega
    by_contra! h
    have := Nat.mul_le_mul_right (A.card-455) h
    omega
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm] at hb
  refine ⟨B,?_,ho,?_⟩
  · by_contra h
    have he := (hg.subAddClosed x).missingPairs_ge_of_not_closed h A
    change ((A ∩ B).card : ℤ) * ((A ∩ B).card - ((A \ B).card:ℤ)) ≤ _ at he
    have := Int.mul_le_mul_of_nonneg_left
      (show (300:ℤ) ≤ ((A ∩ B).card:ℤ) - (A \ B).card by omega)
      (Int.natCast_nonneg (A ∩ B).card)
    omega
  · have he : (A ∩ B).card * (B \ A).card ≤ B.card * 250 := hg.card_holes x
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (A ∩ B).card h
    have h₂ := Nat.mul_le_mul_left (B \ A).card (show 2000 ≤ (A ∩ B).card by omega)
    rw [Nat.mul_comm (B \ A).card (A ∩ B).card] at h₂
    omega

#print axioms few_missing
#print axioms near_coset
end Orchard.RealRows.Rigidity
