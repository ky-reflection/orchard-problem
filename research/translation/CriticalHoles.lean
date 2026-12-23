import research.translation.QuantizationBound
import research.translation.NestedCosets
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

open Lemniscate
open scoped Lemniscate

theorem pure_window (p : Parent H) (sub : S.image lift ⊆ H) :
    (holes S H + 2)*S.card ≤ 2*defects S + holes S H^2 + 12*holes S H + 6 := by
  obtain ⟨C,o,B,_,cl,rfl⟩ := p
  let _ := asGroup o (medial C)
  have h := Rigidity.penalty (group_model o (medial C) S) (smoothSet_subset _ _)
    (exterior_control o (medial C) S) cl (twice_le_four o (medial C) B)
    (flexes_le_three o (medial C) B)
  have e : retained S (B.image Pt.rep) = S :=
    Subset.antisymm (retained_subset _ _) fun _ h => mem_filter.mpr ⟨h,sub (mem_image_of_mem _ h)⟩
  dsimp only at h
  rw [hole_count,intersection_count,e,sub_self, mul_zero,zero_mul,add_zero] at h
  unfold holes
  zify
  linarith

/-- Choose the erased labels from a single odd layer of a product.
Completing any pair of those labels lands in the even layer. -/
theorem choose_holes (m r : ℕ) [NeZero m] (cop : Nat.Coprime 3 m) (le : r ≤ m) :
    ∃ B R : Finset (Pt curve), R ⊆ B ∧ B.card = 2*m ∧ R.card = r ∧
      (∀ p ∈ B, p.rep.z = 1) ∧ (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧
      ∀ p ∈ R, ∀ q ∈ R, star p q ∉ R := by
  obtain ⟨f,i,a,s⟩ := Nested.shifted m cop
  let U := (univ : Finset (ZMod m)) ×ˢ ({1} : Finset (ZMod 2))
  obtain ⟨V,hV,k⟩ := exists_subset_card_eq (show r ≤ U.card by simpa [U,ZMod.card] using le)
  refine ⟨univ.image f,V.image f,image_mono _ (subset_univ _),?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ i,card_univ,Fintype.card_prod,ZMod.card,ZMod.card,mul_comm]
  · rw [card_image_of_injective _ i,k]
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact a x
  · intro p hp q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    rw [s]
    exact mem_image_of_mem _ (mem_univ _)
  intro p hp q hq e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  rw [s] at e
  obtain ⟨z,hz,eq⟩ := mem_image.mp e
  have odd (w) (hw : w ∈ V) := mem_singleton.mp (mem_product.mp (hV hw)).2
  have w := congrArg Prod.snd (i eq)
  change z.2 = -(x.2 + y.2) at w
  rw [odd z hz,odd x hx,odd y hy] at w
  exact (by decide : (1 : ZMod 2) ≠ -(1+1)) w

theorem deletion_family (m r : ℕ) [NeZero m] (cop : Nat.Coprime 3 m) (le : r ≤ m) :
    ∃ S : Finset Point, ∃ H, Parent H ∧ S.image lift ⊆ H ∧
      S.card+r = 2*m ∧ holes S H = r ∧
      2*defects S+r^2 ≤ (r+2)*S.card ∧ (r+2)*S.card ≤ 2*defects S+r^2+12*r+6 := by
  obtain ⟨B,R,sub,b,z,fin,cl,odd⟩ := choose_holes m r cop le
  let A := B \ R
  let S := A.image Nested.plain
  let H := B.image Pt.rep
  have a : A ⊆ B := sdiff_subset
  have eq (p) (hp : p ∈ A) : lift (Nested.plain p) = p.rep :=
    Homogeneous.ext rfl rfl (fin p (a hp)).symm
  have im : S.image lift = A.image Pt.rep := by
    unfold S
    rw [image_image]
    exact image_congr eq
  have k : S.image lift ⊆ H := im ▸ image_mono _ a
  have n : S.card = A.card := by
    rw [← Nested.lift_card,im,card_image_of_injective _ (show Function.Injective (@Pt.rep curve)
      from fun _ _ e => Pt.ext e)]
  have sm : S ⊆ smoothSet S curve.F := fun x hx =>
    retained_smooth S B (mem_filter.mpr ⟨hx,k (mem_image_of_mem _ hx)⟩)
  have hm := (group_model O (medial curve) S).restrict sm
  have lab : S.image (label O) = A := by
    apply Finset.image_injective (show Function.Injective (@Pt.rep curve) from fun _ _ e => Pt.ext e)
    rw [← im,image_image]
    exact image_congr fun _ hx => label_rep O (sm hx)
  have del : B \ A = R := by ext p; simp only [A,mem_sdiff]; grind
  have hr : holes S H = r := by
    have h := card_sdiff_add_card_eq_card k
    unfold H at h
    rw [Nested.lift_card,card_image_of_injective _ (show Function.Injective (@Pt.rep curve)
      from fun _ _ e => Pt.ext e)] at h
    have v := card_sdiff_add_card_eq_card sub
    unfold holes H
    unfold A at n
    omega
  have nb := NeZero.pos m
  have p : Parent H := (parent_iff _).mpr ⟨curve,B,card_pos.mp (by omega),cl,rfl⟩
  have sum : S.card+r = 2*m := by
    rw [n,← z,← b]
    exact card_sdiff_add_card_eq_card sub
  have hc : CompletionClosed (star O O) B := by
    intro x hx y hy
    rw [completion O (medial curve)]
    exact cl x hx y hy
  have id := pure_identity hm hc (by rw [lab]; exact a)
  have miss : missingPairs (star O O) R = R ×ˢ R := by
    ext w
    simp only [mem_missingPairs,mem_product,completion O (medial curve)]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,odd _ h.1 _ h.2⟩⟩
  rw [lab,correction,del,miss,card_product,z] at id
  have upper := pure_window p k
  rw [hr] at upper
  exact ⟨S,H,p,k,sum,hr,by rw [sq]; omega,upper⟩

end Spectrum

end Orchard.RealRows.TheoremC
