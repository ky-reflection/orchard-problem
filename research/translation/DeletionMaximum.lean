import research.translation.FreeDeletion

/-! Sharp maximum in the pure deletion class. Place the surviving labels
in a single affine chart. Deleted labels may lie at infinity. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic Lemniscate

def FromCoset (S : Finset Point) (r : ℕ) : Prop :=
  ∃ (C : Curve) (o : Pt C) (A B : Finset (Pt C)) (u v : ℝ),
    letI := asGroup o (medial C)
    CompletionClosed (star o o) B ∧ A ⊆ B ∧ (B \ A).card = r ∧
      (∀ x ∈ A, x.rep.den u v ≠ 0) ∧ A.image (place u v) = S

theorem deletion_upper {S : Finset Point} {r : ℕ} (hd : FromCoset S r) :
    6*triples S + (r+3)*S.card ≤ S.card*S.card + manyBonus S.card r := by
  obtain ⟨C,o,A,B,u,v,hc,hs,hr,ht,rfl⟩ := hd
  let _ := asGroup o (medial C)
  have hm : GroupModel (A.image (place u v)) (star o o) (readLabel o A u v) :=
    placed_model ht o (medial C)
  have hu := many_upper hc hs rfl (twice_le_four o (medial C) B) (flexes_le_three o (medial C) B)
  rw [hm.count,placed_full ht o,card_image_of_injOn (place_inj ht),← hr]
  exact hu

theorem best_group (N : ℕ) (hn : 0 < N) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : DecidableEq K) (_ : Fintype K),
      Fintype.card K = N ∧ (flexes 0 (univ : Finset K)).card = Nat.gcd 3 N ∧
      (fibre 0 (univ : Finset K) 0).card = Nat.gcd 4 N ∧
      ∃ f : K →+ Pt curve, Function.Injective f := by
  have aux (m k : ℕ) [NeZero m] [NeZero k] (hk : k=1 ∨ k=2) (he : m*k = N)
      (h₃ : Nat.gcd 3 m = Nat.gcd 3 N) (h₂ : two m*k = Nat.gcd 4 N) :
      ∃ (K : Type) (_ : AddCommGroup K) (_ : DecidableEq K) (_ : Fintype K),
        Fintype.card K = N ∧ (flexes 0 (univ : Finset K)).card = Nat.gcd 3 N ∧
        (fibre 0 (univ : Finset K) 0).card = Nat.gcd 4 N ∧
        ∃ f : K →+ Pt curve, Function.Injective f := by
    obtain ⟨ht,hf⟩ := product_data m k hk
    exact ⟨ZMod m × ZMod k,inferInstance,inferInstance,inferInstance,
      by simpa [Fintype.card_prod,ZMod.card] using he,ht.trans h₃,hf.trans h₂,real_embedding m k hk⟩
  by_cases h : N%4 = 0
  · have : NeZero (N/2) := ⟨by omega⟩
    apply aux (N/2) 2 (.inr rfl) (by omega)
    · rw [gcd_three,gcd_three]; split_ifs <;> omega
    rw [two,gcd_four]; split_ifs <;> omega
  have : NeZero N := ⟨by omega⟩
  apply aux N 1 (.inl rfl) (by omega) rfl
  rw [two,gcd_four]; split_ifs <;> omega

theorem deletion_attain (n r : ℕ) (hr : 1 ≤ r)
    (hl : occupied (r-1) < (n+r) / Nat.gcd 4 (n+r)) :
    ∃ S : Finset Point, S.card = n ∧ FromCoset S r ∧
      6*triples S + (r+3)*n = n*n + manyBonus n r := by
  obtain ⟨K,inst,dec,fin,hN,h₃,h₂,f,hf⟩ := best_group (n+r) (by omega)
  have hp := partners_count K
  rw [hN,h₂] at hp
  have hpos : 0 < Nat.gcd 4 (n+r) := Nat.gcd_pos_of_pos_left _ (by decide)
  have hc : (partners K).card = (n+r) / Nat.gcd 4 (n+r) := by
    exact (Nat.div_eq_of_eq_mul_left hpos hp).symm
  obtain ⟨R,hs,hR,hr'⟩ := choose_free (K := K) r
    (by rw [h₃]; exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _))
    (by rw [h₂]; exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _))
    (by rw [hc]; exact hl)
  let A := univ \ R
  have ha : A.card = n := by
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hN,hR]
    omega
  obtain ⟨u,v,_,ht⟩ := restore_common_chart ∅ (A.image f)
  let S := (A.image f).image (place u v)
  obtain ⟨g,hm,hg⟩ := labels_in_chart 0 f (by intros; simp) hf A ht
  have hS : S.card = n := hm.card_labels.symm.trans ((congrArg card hg).trans ha)
  refine ⟨S,hS,?_,?_⟩
  · refine ⟨curve,O,A.image f,univ.image f,u,v,?_,image_mono f (subset_univ A),?_,ht,rfl⟩
    · change CompletionClosed (star O O) (univ.image f)
      rw [flex]
      intro x hx y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨0-(a+b),mem_univ _,by rw [map_sub,map_zero,map_add]; rfl⟩
    rw [card_sdiff_of_subset (image_mono f (subset_univ A)),card_image_of_injective _ hf,
      card_image_of_injective _ hf,card_univ,hN,ha]
    omega
  have he := free_count hs hr'
  change (univ \ R).card = n at ha
  rw [ha,hR,h₃,h₂] at he
  unfold S
  rw [hm.count,hg,manyBonus]
  exact he.trans (by omega)

def deletionTarget (n r : ℕ) := (n*n + manyBonus n r - (r+3)*n)/6

theorem deletion_maximum (n r : ℕ) (hr : 1 ≤ r)
    (hl : occupied (r-1) < (n+r) / Nat.gcd 4 (n+r)) :
    (∃ S : Finset Point, S.card = n ∧ FromCoset S r ∧ triples S = deletionTarget n r) ∧
    ∀ S : Finset Point, S.card = n → FromCoset S r → triples S ≤ deletionTarget n r := by
  obtain ⟨S,hs,hd,ht⟩ := deletion_attain n r hr hl
  unfold deletionTarget
  refine ⟨⟨S,hs,hd,by omega⟩,?_⟩
  intro T hT h
  have hu := deletion_upper h
  rw [hT] at hu
  omega

#print axioms deletion_maximum

end Orchard.RealRows.Second
