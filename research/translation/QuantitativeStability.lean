import research.translation.QuadraticSupport
import research.translation.HoleUnique

/-! From a bounded missing-pair count to a closed coset. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Quantization
open ProjectiveCubic

variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G}
  {κ : G} {A : Finset G} {b k : ℕ}

theorem missing_bound (hm : GroupModel W κ g) (hw : W ⊆ S)
    (hb : 1 ≤ b) (hn : 10000000*b*b ≤ S.card)
    (hd : defects S ≤ b*S.card) (ho : (S \ W).card ≤ 200*b) :
    (missingPairs κ (W.image g)).card ≤ 210*b*(W.image g).card := by
  have row (p : Point) (hp : p ∈ W) :
      (missingRow κ (W.image g) (g p)).card ≤ 201*b + defectDegree S p := by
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
  have hs := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hs
  have h := sum_le_sum_of_subset (f := defectDegree S) hw
  rw [sum_defectDegree] at h
  rw [card_sdiff_of_subset hw] at ho
  rw [mul_assoc] at hn
  have := Nat.le_mul_self b
  have hv := Nat.mul_le_mul_left b (show S.card ≤ 2*W.card by omega)
  nlinarith only [hs,h,hv,hd]

theorem recover_coset (hk : 1 ≤ k) (hn : 100*k ≤ A.card)
    (hd : (missingPairs κ A).card ≤ k*A.card) :
    ∃ B : Finset G, CompletionClosed κ B ∧
      (A \ B).card ≤ 2*k ∧ (B \ A).card ≤ 3*k := by
  have hn' : 100*(k:ℤ) ≤ A.card := by omega
  have hk' : 1 ≤ (k:ℤ) := by omega
  have hd' : ((missingPairs κ A).card : ℤ) ≤ (k:ℤ)*A.card := by exact_mod_cast hd
  have gap (h : G) : (lostBy A h).card ≤ 2*k ∨ A.card ≤ (lostBy A h).card + 2*k := by
    by_contra! hh
    have hi := translation_product_le_missingPairs κ A h
    have ht := mul_nonneg (show (0:ℤ) ≤ (lostBy A h).card - 2*k by omega)
      (show (0:ℤ) ≤ (A.card:ℤ) - (lostBy A h).card - 2*k by omega)
    nlinarith only [hi,ht,hn',hk',hd']
  have hg : TranslationGap A (2*k) := ⟨by omega,fun h _ => by have := gap h; omega⟩
  have hp : ∃ x ∈ A, (missingRow κ A x).card ≤ k := by
    by_contra! h
    have hh := card_missingPairs_ge_rows (κ := κ) (s := A) (Subset.refl A) (n := k+1)
      (fun x hx => h x hx)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm A.card k] at hh
    omega
  obtain ⟨x,hx,hcost⟩ := hp
  let B := shortCoset A (2*k) x
  have ho : (A \ B).card ≤ 2*k := by
    have he : (A \ B).card * (A.card - 3*k) ≤ (missingPairs κ A).card := by
      apply card_missingPairs_ge_rows sdiff_subset
      intro y hy
      have hne : ¬(lostBy A (y-x)).card ≤ 2*k :=
        fun h => (mem_sdiff.mp hy).2 ((mem_shortCoset hg.small).mpr h)
      have := gap (y-x)
      have := card_lostBy_sub_le_rows κ A x y
      omega
    by_contra! h
    have hh := (Nat.mul_le_mul_right (A.card-3*k) h.le).trans (he.trans hd)
    rw [Nat.mul_sub] at hh
    have hn₁ := Nat.mul_le_mul_left k hn
    have hk₁ := Nat.le_mul_self k
    have he' := Nat.le_add_of_sub_le hh
    nlinarith only [hn₁,hk₁,hk,he']
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm] at hb
  refine ⟨B,?_,ho,?_⟩
  · by_contra h
    have he := (hg.subAddClosed x).missingPairs_ge_of_not_closed h A
    change ((A ∩ B).card : ℤ) * ((A ∩ B).card - ((A \ B).card:ℤ)) ≤ _ at he
    have hv : (A.card:ℤ) ≤ (A ∩ B).card + 2*(k:ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg k)
    have ht := mul_le_mul_of_nonneg_left
      (show 3*(k:ℤ) ≤ ((A ∩ B).card:ℤ) - (A \ B).card by omega)
      (Int.natCast_nonneg (A ∩ B).card)
    have hl := mul_le_mul_of_nonneg_left (show 98*(k:ℤ) ≤ (A ∩ B).card by omega)
      (Int.natCast_nonneg k)
    nlinarith only [hm,ht,hl,he,hd',hk']
  · have he : (A ∩ B).card * (B \ A).card ≤ B.card * (2*k) := hg.card_holes x
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (A ∩ B).card h.le
    have h₂ := Nat.mul_le_mul_left (B \ A).card (show 98*k ≤ (A ∩ B).card by omega)
    have h₃ := Nat.mul_le_mul_left k hb.le
    have h₄ := Nat.mul_le_mul_left k hb.ge
    have h₅ := Nat.mul_le_mul_left k h.le
    nlinarith only [h₁,h₂,h₃,h₄,h₅,he,hk]

#print axioms recover_coset
private theorem weight_bound {a e r n d b : ℤ} (hb : 1 ≤ b)
    (hn : 10000000*b*b ≤ n) (hd : d ≤ b*n)
    (hs : n = a+e) (he : 0 ≤ e) (he' : e ≤ 624*b)
    (hr : 0 ≤ r) (hr' : r ≤ 630*b)
    (hp : r*(a-r-12) + 2*e*(a-3*r-e-18) ≤ 2*(d-n+3)) :
    r + 2*e + 2 ≤ 2*b := by
  have h₁ := mul_self_le_mul_self hr hr'
  have h₂ := mul_self_le_mul_self he he'
  have h₃ := mul_le_mul he' hr' hr (by omega)
  have h₄ : r*r + 7*e*r + 4*e*e + 12*r + 36*e + 6 < n := by
    nlinarith only [h₁,h₂,h₃,hb,he',hr',hn]
  by_contra! h
  have h₅ := mul_le_mul_of_nonneg_right
    (show 2*b+1 ≤ r+2*e+2 by omega) (show 0 ≤ n by nlinarith only [hn,hb])
  rw [show a = n-e by omega] at hp
  linarith only [h₄,h₅,hp,hd]

-- Compare models as sets of normalized projective points. A hole can
-- lie at infinity. Every smooth original is included in the intersection test.
def Model (S : Finset Point) (b : ℕ) (H : Finset Homogeneous) : Prop :=
  ∃ (C : Curve) (o : Pt C) (B : Finset (Pt C)),
    letI := asGroup o (medial C)
    let A := (smoothSet S C.F).image (label o)
    CompletionClosed (star o o) B ∧ H = B.image Pt.rep ∧
      (B \ A).card + 2*(S.card - (A ∩ B).card) + 2 ≤ 2*b

theorem model_exists (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card) : ∃ H, Model S b H := by
  obtain ⟨C,ho⟩ := quadratic_support hb hd hn
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  let _ := asGroup o (medial C)
  let W := smoothSet S C.F
  let A := W.image (label o)
  have hm : GroupModel W (star o o) (label o) := group_model o (medial C) S
  have hw : W ⊆ S := smoothSet_subset _ _
  have ht := card_sdiff_add_card_eq_card hw
  have ha : A.card = W.card := hm.card_labels
  change (S \ W).card ≤ 200*b at ho
  have hs : 10000000*b ≤ S.card := by
    rw [mul_assoc] at hn
    have := Nat.le_mul_self b
    omega
  obtain ⟨B,hc,he,hr⟩ := recover_coset (k := 210*b) (by omega)
    (by omega : 100*(210*b) ≤ A.card) (missing_bound hm hw hb hn hd ho)
  have hp := Rigidity.penalty hm hw (exterior_control o (medial C) S) hc
    (twice_le_four o (medial C) B) (flexes_le_three o (medial C) B)
  have := card_sdiff_add_card_inter A B
  have h := weight_bound (a := ((A ∩ B).card : ℤ)) (e := (S.card:ℤ) - (A ∩ B).card)
    (r := (B \ A).card) (n := S.card) (d := defects S) (b := b) (by omega)
    (by exact_mod_cast hn) (by exact_mod_cast hd) (by omega) (by omega)
    (by omega) (by omega) (by omega) hp
  refine ⟨B.image Pt.rep,C,o,B,hc,rfl,?_⟩
  change (B \ A).card + 2*(S.card - (A ∩ B).card) + 2 ≤ 2*b
  omega

#print axioms model_exists

variable {H H' : Finset Homogeneous}

theorem Model.core (h : Model S b H) :
    ∃ X ⊆ S, S.card ≤ X.card + b ∧
      ∀ Y ⊆ X, S.card ≤ Y.card + 2*b → 10*b+10 ≤ S.card →
        ∃ (C : Curve) (o : Pt C) (B : Finset (Pt C)),
          Second.Parent Y o B ∧ H = B.image Pt.rep := by
  obtain ⟨C,o,B,hc,he,hb⟩ := h
  let W := smoothSet S C.F
  let A := W.image (label o)
  let X := W.filter fun p => label o p ∈ B
  have hw : X ⊆ W := filter_subset _ _
  have hs : W ⊆ S := smoothSet_subset _ _
  have hX : X.image (label o) = A ∩ B := by
    ext x
    simp [X,A]
    grind
  have hi := label_inj o S
  have ha := card_image_of_injOn (hi.mono (show (X : Set Point) ⊆ W from hw))
  rw [hX] at ha
  change (B \ A).card + 2*(S.card - (A ∩ B).card) + 2 ≤ 2*b at hb
  refine ⟨X,hw.trans hs,by omega,?_⟩
  intro Y hy hsize hn
  have hu : Y ⊆ W := hy.trans hw
  have hsm : smoothSet Y C.F = Y := by
    apply Subset.antisymm (smoothSet_subset _ _)
    exact fun x hx => mem_smoothSet.mpr ⟨hx,(mem_smoothSet.mp (hu hx)).2⟩
  have hsub : Y.image (label o) ⊆ B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hy ha)).2
  have hyc := card_image_of_injOn (hi.mono (show (Y : Set Point) ⊆ W from hu))
  have h₁ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₁
  have h₂ := card_sdiff_add_card_eq_card hsub
  have h₃ := card_le_card (hw.trans hs)
  exact ⟨C,o,B,⟨hsm,hc,hsub,by omega⟩,he⟩

theorem Model.unique (h : Model S b H) (h' : Model S b H') (hn : 10*b+10 ≤ S.card) :
    H = H' := by
  obtain ⟨X,hx,h₁,g⟩ := h.core
  obtain ⟨Y,hy,h₂,g'⟩ := h'.core
  have hu := card_le_card (union_subset hx hy)
  have hi := card_union_add_card_inter X Y
  have hs : S.card ≤ (X ∩ Y).card + 2*b := by omega
  obtain ⟨C,o,B,hb,he⟩ := g _ inter_subset_left hs hn
  obtain ⟨C',o',B',hb',he'⟩ := g' _ inter_subset_right hs hn
  rw [he,he']
  exact (Second.parent_unique hb hb' (by omega)).2.1

/-- The recovered projective point set is unique across equations and origins. -/
theorem quantitative_stability (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card) : ∃! H, Model S b H := by
  obtain ⟨H,h⟩ := model_exists hb hd hn
  rw [mul_assoc] at hn
  have := Nat.le_mul_self b
  exact ⟨H,h,fun _ h' => h'.unique h (by omega)⟩

#print axioms quantitative_stability

end Orchard.RealRows.Quantization
