import Orchard.ArcCommon

/-!
# Counting ordered triples between three finite sets

All coordinates may coincide. Working in the integers lets a success
count be subtracted from the corresponding rectangle of possible
partners without additional truncation bounds.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ a b c x y z : G} {A X Y Z X' Y' Z' : Finset G}

def arcBox (κ : G) (X Y Z : Finset G) :=
  (X ×ˢ Y).filter fun p => arcRefl κ p.1 p.2 ∈ Z

def arcN (κ : G) (X Y Z : Finset G) : ℤ := (arcBox κ X Y Z).card

@[simp] theorem mem_arcBox {p : G × G} : p ∈ arcBox κ X Y Z ↔
    p.1 ∈ X ∧ p.2 ∈ Y ∧ arcRefl κ p.1 p.2 ∈ Z := by
  simp only [arcBox,mem_filter,mem_product,and_assoc]

theorem arcN_nonneg (κ : G) (X Y Z : Finset G) : 0 ≤ arcN κ X Y Z := Int.natCast_nonneg _

theorem arcN_bound (κ : G) (X Y Z : Finset G) : arcN κ X Y Z ≤ (X.card:ℤ)*Y.card := by
  rw [← Nat.cast_mul,← card_product]
  exact Int.ofNat_le.mpr (card_le_card (filter_subset _ _))

theorem arcN_swap (κ : G) (X Y Z : Finset G) : arcN κ X Y Z = arcN κ Y X Z := by
  unfold arcN
  congr 1
  refine card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
    exact mem_arcBox.mpr ⟨hy,hx,by simpa only [Prod.swap,arcRefl,add_comm y x] using hz⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
  exact ⟨(y,x),mem_arcBox.mpr ⟨hy,hx,by simpa only [arcRefl,add_comm y x] using hz⟩,rfl⟩

theorem arcN_flip (κ : G) (X Y Z : Finset G) : arcN κ X Y Z = arcN κ X Z Y := by
  unfold arcN
  congr 1
  refine card_bij (fun p _ => (p.1,arcRefl κ p.1 p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
    exact mem_arcBox.mpr ⟨hx,hz,by simpa only [arcRefl_refl] using hy⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    exact Prod.ext rfl (arcRefl_inj κ _ he)
  intro p hp
  obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
  exact ⟨(p.1,arcRefl κ p.1 p.2),mem_arcBox.mpr
    ⟨hx,hz,by simpa only [arcRefl_refl] using hy⟩,by simp⟩

theorem arcN_rotate (κ : G) (X Y Z : Finset G) : arcN κ X Y Z = arcN κ Y Z X := by
  rw [arcN_swap,arcN_flip]

theorem arcN_right (κ : G) (X Y Z : Finset G) : arcN κ X Y Z ≤ (Y.card:ℤ)*Z.card := by
  rw [arcN_rotate]
  exact arcN_bound _ _ _ _

theorem arcN_restrict
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x+y+z=κ → x ∈ X' ∧ y ∈ Y' ∧ z ∈ Z') :
    arcN κ X Y Z ≤ arcN κ X' Y' Z' := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hx,hy,hz⟩ := mem_arcBox.mp hp
  exact mem_arcBox.mpr (h _ hx _ hy _ hz (arcRefl_eq _ _ _))

theorem arcN_mono (κ : G) (hx : X ⊆ X') (hy : Y ⊆ Y') (hz : Z ⊆ Z') :
    arcN κ X Y Z ≤ arcN κ X' Y' Z' :=
  arcN_restrict fun _ ha _ hb _ hc _ => ⟨hx ha,hy hb,hz hc⟩

theorem arcN_split (κ : G) (h : Disjoint X X') (Y Z : Finset G) :
    arcN κ (X ∪ X') Y Z = arcN κ X Y Z + arcN κ X' Y Z := by
  have he : arcBox κ (X ∪ X') Y Z = arcBox κ X Y Z ∪ arcBox κ X' Y Z := by
    ext p
    simp only [mem_arcBox,mem_union,or_and_right]
  have hd : Disjoint (arcBox κ X Y Z) (arcBox κ X' Y Z) :=
    disjoint_left.mpr fun _ hx hx' =>
      disjoint_left.mp h (mem_arcBox.mp hx).1 (mem_arcBox.mp hx').1
  unfold arcN
  rw [he,card_union_of_disjoint hd,Nat.cast_add]

theorem arcN_split₂ (κ : G) (h : Disjoint Y Y') (X Z : Finset G) :
    arcN κ X (Y ∪ Y') Z = arcN κ X Y Z + arcN κ X Y' Z := by
  rw [arcN_swap,arcN_split _ h,arcN_swap κ Y,arcN_swap κ Y']

theorem arcN_split₃ (κ : G) (h : Disjoint Z Z') (X Y : Finset G) :
    arcN κ X Y (Z ∪ Z') = arcN κ X Y Z + arcN κ X Y Z' := by
  rw [arcN_flip,arcN_split₂ _ h,arcN_flip κ X Z,arcN_flip κ X Z']

theorem arcN_square (κ : G) (X : Finset G) (hd : Disjoint Y Z) :
    arcN κ X (Y ∪ Z) (Y ∪ Z) =
      arcN κ X Y Y + 2 * arcN κ X Z Y + arcN κ X Z Z := by
  rw [arcN_split₂ _ hd,arcN_split₃ _ hd,arcN_split₃ _ hd,arcN_flip κ X Y Z]
  ring

theorem arcN_rows (κ : G) (X Y Z : Finset G) :
    arcN κ X Y Z = ∑ x ∈ X, arcN κ {x} Y Z := by
  induction X using Finset.induction_on with
  | empty => simp [arcN,arcBox]
  | @insert x X hx ih =>
    rw [sum_insert hx,← singleton_union,arcN_split _ (disjoint_singleton_left.mpr hx),ih]

theorem arcN_row (κ x : G) (Y Z : Finset G) :
    arcN κ {x} Y Z = ((Y.filter fun y => arcRefl κ x y ∈ Z).card:ℤ) := by
  unfold arcN
  congr 1
  symm
  refine card_bij (fun y _ => (x,y)) (fun _ hy => mem_arcBox.mpr
    ⟨mem_singleton_self _,mem_filter.mp hy⟩) (fun _ _ _ _ he => Prod.mk.inj he |>.2) ?_
  rintro ⟨z,y⟩ hp
  obtain ⟨hz,hy,ht⟩ := mem_arcBox.mp hp
  exact ⟨y,mem_filter.mpr ⟨hy,by rw [← mem_singleton.mp hz]; exact ht⟩,
    Prod.ext (mem_singleton.mp hz).symm rfl⟩

theorem arcN_missing (κ x : G) (A : Finset G) :
    arcN κ {x} A A + (missingRow κ A x).card = (A.card:ℤ) := by
  rw [arcN_row,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s := A) (fun y => arcRefl κ x y ∈ A))

end Orchard

#print axioms Orchard.arcN_flip
#print axioms Orchard.arcN_square
#print axioms Orchard.arcN_rows
#print axioms Orchard.arcN_missing
