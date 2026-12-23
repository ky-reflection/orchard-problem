import research.translation.BandFinite
import research.translation.CriticalScale
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

open Lemniscate
open scoped Lemniscate

theorem fibre {m D : ℕ} [NeZero m] [NeZero D] (h : m ∣ D) (a : ZMod m) :
    (univ.filter fun x : ZMod D => ZMod.castHom h (ZMod m) x = a).card = D/m := by
  let f := ZMod.castHom h (ZMod m)
  let X (y : ZMod m) := {x : ZMod D // f x = y}
  have eq (y : ZMod m) : Fintype.card (X y) = Fintype.card (X a) := by
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective h (a-y)
    change f z = a-y at hz
    refine Fintype.card_congr ⟨fun x => ⟨x.val+z,?_⟩,fun x => ⟨x.val-z,?_⟩,?_,?_⟩
    · rw [map_add,x.property,hz]; abel
    · rw [map_sub,x.property,hz]; abel
    · intro x; exact Subtype.ext (add_sub_cancel_right _ _)
    · intro x; exact Subtype.ext (sub_add_cancel _ _)
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,ZMod.card] at e
  change ∑ y, Fintype.card (X y) = D at e
  simp_rw [eq] at e
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at e
  change (univ.filter fun x : ZMod D => f x = a).card = _
  rw [← Fintype.card_subtype]
  exact (Nat.mul_div_cancel_left (Fintype.card (X a)) (NeZero.pos m)).symm.trans
    (congrArg (· / m) e)

theorem layers (d l r : ℕ) (hd : 0 < d) (hl : 0 < l) (dr : d ≤ r) (big : r ≤ l*d) :
    ∃ B R : Finset (Pt curve), R ⊆ B ∧ B.card = 4*l*d ∧ R.card = r ∧
      (∀ x ∈ B \ R, x.rep.z = 1) ∧ CompletionClosed (star O O) B ∧
      (missingPairs (star O O) R).card + d^2 = r^2 := by
  let M := 4*l*d
  have : NeZero M := ⟨by unfold M; positivity⟩
  have : NeZero (4*l) := ⟨by positivity⟩
  let u : 4*l ∣ M := dvd_mul_right _ _
  have v : 4 ∣ M := ⟨l*d,mul_assoc ..⟩
  let f := ZMod.castHom u (ZMod (4*l))
  let g := ZMod.castHom v (ZMod 4)
  let U := univ.filter fun x : ZMod M => f x = 0
  let V := univ.filter fun x : ZMod M => g x = 1
  have a : U.card = d := (fibre u 0).trans (Nat.mul_div_cancel_left _ (by positivity))
  have b : V.card = l*d := (fibre v 1).trans (by unfold M;rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)])
  obtain ⟨W,w,z⟩ := exists_subset_card_eq (show r-d ≤ V.card by omega)
  have gu (x) (hx : x ∈ U) : g x = 0 := by
    let h := ZMod.castHom (show 4 ∣ 4*l from dvd_mul_right _ _) (ZMod 4)
    have e : f x = 0 := (mem_filter.mp hx).2
    have k : g x = h (f x) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x,map_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
    rw [k,e,map_zero]
  have gw (x) (hx : x ∈ W) : g x = 1 := (mem_filter.mp (w hx)).2
  have dis : Disjoint U W := disjoint_left.mpr fun x hx hy => (by decide : (0:ZMod 4) ≠ 1) ((gu x hx).symm.trans (gw x hy))
  let A := U ∪ W
  have size : A.card = r := by unfold A; rw [card_union_of_disjoint dis]; omega
  have comp (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      -(x+y) ∈ A ↔ x ∈ U ∧ y ∈ U := by
    constructor
    · intro hz
      have tag (t) (ht : t ∈ A) : g t = 0 ∨ g t = 1 :=
        (mem_union.mp ht).imp (gu t) (gw t)
      have rel := tag _ hz
      rw [map_neg,map_add] at rel
      rcases mem_union.mp hx with x0|x1 <;> rcases mem_union.mp hy with y0|y1
      · exact ⟨x0,y0⟩
      · rw [gu _ x0,gw _ y1] at rel; exact False.elim ((by decide : ¬ (-(0+1) = (0:ZMod 4) ∨ -(0+1) = (1:ZMod 4))) rel)
      · rw [gw _ x1,gu _ y0] at rel; exact False.elim ((by decide : ¬ (-(1+0) = (0:ZMod 4) ∨ -(1+0) = (1:ZMod 4))) rel)
      · rw [gw _ x1,gw _ y1] at rel; exact False.elim ((by decide : ¬ (-(1+1) = (0:ZMod 4) ∨ -(1+1) = (1:ZMod 4))) rel)
    rintro ⟨x0,y0⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by
      rw [map_neg,map_add,(mem_filter.mp x0).2,(mem_filter.mp y0).2,zero_add,neg_zero]⟩)
  obtain ⟨h,i,_⟩ := Second.arc_embedding M
  let R := A.image h
  let D := U.image h
  have sub : D ⊆ R := image_mono _ subset_union_left
  have rc : R.card = r := (card_image_of_injective _ i).trans size
  have dc : D.card = d := (card_image_of_injective _ i).trans a
  refine ⟨univ.image h,R,image_mono _ (subset_univ _),?_,rc,?_,?_,?_⟩
  · rw [card_image_of_injective _ i,card_univ,ZMod.card]
  · intro x hx
    apply Nested.affine
    intro e
    exact (mem_sdiff.mp hx).2 (e.symm ▸ (map_zero h ▸ mem_image_of_mem h
      (show (0 : ZMod M) ∈ A from mem_union_left _ (mem_filter.mpr ⟨mem_univ _,map_zero _⟩)) :
      (0 : Pt curve) ∈ R))
  · intro x hx y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    rw [show star O O = (0 : Pt curve) from flex,zero_sub,← map_add,← map_neg]
    exact mem_image_of_mem _ (mem_univ _)
  have eq : missingPairs (star O O) R = (R ×ˢ R) \ (D ×ˢ D) := by
    ext ⟨x,y⟩
    rw [mem_missingPairs]
    refine Iff.trans ?_ (show (x,y) ∈ (R ×ˢ R) \ (D ×ˢ D) ↔ _ from mem_sdiff).symm
    simp only [mem_product]
    have im (T : Finset (ZMod M)) (x : ZMod M) : h x ∈ T.image h ↔ x ∈ T :=
      ⟨fun g => by obtain ⟨y,k,e⟩ := mem_image.mp g; exact i e ▸ k,mem_image_of_mem _⟩
    by_cases hx : x ∈ R
    · by_cases hy : y ∈ R
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
        simp only [R,D,show star O O = (0 : Pt curve) from flex,zero_sub,← map_add,← map_neg,im,
          ha,hb,comp a ha b hb,true_and]
      · simp [hy]
    · simp [hx]
  have e := card_sdiff_add_card_eq_card (product_subset_product sub sub)
  rw [eq,← dc,← rc,sq,sq,← card_product,← card_product]
  exact e

end Spectrum.Band
end Orchard.RealRows.TheoremC
