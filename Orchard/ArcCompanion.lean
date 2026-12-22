import Orchard.ArcRigidity
import Orchard.ArcBoxBudget

/-!
# Missing companion points

For each missing completion, at most two ordered partners per
exterior original are on exact triples. Rigidity keeps all
completions of the repeated endpoint inside a single translate,
so this bound applies to the complement of its opposite fibre.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ x : G} {X Y A : Finset G} {k : ℕ} {D : Finset (G × G)}

def ArcPencil (κ : G) (A : Finset G) (k : ℕ) (D : Finset (G × G)) : Prop :=
  ∀ z ∉ A, ((offFailures κ A D).filter fun p => arcRefl κ p.1 p.2 = z).card ≤ 2*k

theorem ArcPencil.restricted (hp : ArcPencil κ A k D) (Z : Finset G) :
    ((offFailures κ A D).filter fun p => arcRefl κ p.1 p.2 ∈ Z \ A).card ≤
      2*k*(Z \ A).card := by
  apply card_le_mul_card_image_of_maps_to (f := fun p : G × G => arcRefl κ p.1 p.2)
    (fun _ ha => (mem_filter.mp ha).2)
  intro z hz
  refine le_trans ?_ (hp z (mem_sdiff.mp hz).2)
  apply card_le_card
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩

theorem ArcPencil.companion (hp : ArcPencil κ A k D)
    (hx : X ⊆ A) (hy : Y ⊆ A) (hx₀ : x ∈ X)
    (hxy : ∀ u ∈ X, ∀ v ∈ X, ∀ z ∈ A, u+v+z=κ → z ∈ Y)
    (hl : (X.card:ℤ)*Y.card - arcN κ Y X X < (Y.card:ℤ)-1)
    (hsize : (X.card:ℤ) < 2*Y.card) :
    max 0 (((X.card:ℤ)-2*k)*(X.card-Y.card)-X.card) ≤ arcDef D X X := by
  have hr := arc_preserve hl
  let Z := X.image (arcRefl κ x)
  have hZ : Z.card = X.card := card_image_of_injective _ (arcRefl_inj _ _)
  have hs : Y ⊆ Z ∩ A := by
    intro y hm
    exact mem_inter.mpr ⟨mem_image.mpr
      ⟨_,hr y hm x hx₀,by unfold arcRefl; abel⟩,hy hm⟩
  have hc : ((Z \ A).card:ℤ) ≤ X.card-(Y.card:ℤ) := by
    have := card_le_card hs
    have := card_sdiff_add_card_inter Z A
    omega
  have hz (u v : G) (hu : u ∈ X) (hv : v ∈ X) : arcRefl κ u v ∈ Z := by
    exact mem_image.mpr ⟨_,arc_ternary hr hsize hu hv hx₀,by unfold arcRefl; abel⟩
  let F := (offFailures κ A D).filter fun p => arcRefl κ p.1 p.2 ∈ Z \ A
  have hbox : arcN κ X X Y ≤ (X.card:ℤ)*Y.card := by
    rw [arcN_flip]
    exact arcN_bound _ _ _ _
  have ht : X ×ˢ X ⊆ arcBox κ X X Y ∪ arcRectangle D X X ∪ X.diag ∪ F := by
    intro p hm
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    by_cases he : arcRefl κ p.1 p.2 ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_arcBox.mpr
        ⟨hu,hv,hxy _ hu _ hv _ he (arcRefl_eq _ _ _)⟩)))
    by_cases hd : p ∈ D
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_arcRectangle.mpr ⟨hd,hu,hv⟩)))
    by_cases hne : p.1 = p.2
    · exact mem_union_left _ (mem_union_right _ (mem_diag.mpr ⟨hu,hne⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_missingPairs.mpr ⟨hx hu,hx hv,he⟩,hne,hd⟩,
       mem_sdiff.mpr ⟨hz _ _ hu hv,he⟩⟩)
  have htotal := Int.ofNat_le.mpr ((card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (le_refl _))) (hp.restricted Z))))
  rw [card_product,diag_card] at htotal
  push_cast at htotal
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℤ) ≤ 2*k)
  refine max_le (arcDef_nonneg _ _ _) ?_
  unfold arcN at hbox
  unfold arcDef
  linarith only [hbox,hm,htotal]

end Orchard

#print axioms Orchard.ArcPencil.companion
