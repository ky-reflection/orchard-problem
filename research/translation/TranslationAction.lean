import research.translation.TranslationOrbit

/-!
Uniform multiplication, commutation and separation on the original points.
Choose extensions once, fixing all points outside the certified chart.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Translations
open Votes
variable {S W : Finset Point} {G : Type*} [AddCommGroup G] {g : Point → G} {κ : G}

def dist (S : Finset Point) (f g : Point → Point) :=
  (S.filter fun x => f x ≠ g x).card

namespace Chart
variable (C : Chart S W κ g)
include C

private theorem lift (h : G) :
    ∃ R : Equiv.Perm Point, Shift W g h R ∧
      (∀ x ∈ W, R x ∈ W) ∧ (∀ x ∉ W, R x = x) := by
  obtain ⟨P,hp,he⟩ := extend C.model (Subset.refl W) h
  have hi : W.image P = W := eq_of_subset_of_card_le (image_subset_iff.mpr hp)
    (by rw [card_image_of_injective _ P.injective])
  have inv (x : Point) (hx : x ∈ W) : P.symm x ∈ W := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ W.image P by rwa [hi])
    simpa
  let R : Equiv.Perm Point :=
    { toFun := fun x => if x ∈ W then P x else x
      invFun := fun x => if x ∈ W then P.symm x else x
      left_inv := by
        intro x
        by_cases hx : x ∈ W
        · simp [hx,hp _ hx]
        simp [hx]
      right_inv := by
        intro x
        by_cases hx : x ∈ W
        · simp [hx,inv _ hx]
        simp [hx] }
  refine ⟨R,?_,?_,?_⟩
  · intro x hx y hy h
    exact (ite_eq_left hx : R x = P x).trans (he _ hx _ hy h)
  · intro x hx
    rw [show R x = P x from ite_eq_left hx]
    exact hp _ hx
  exact fun x hx => ite_eq_right hx

theorem family :
    ∃ T : C.group → Equiv.Perm Point, T 0 = 1 ∧ ∀ h,
      Shift W g h.val (T h) ∧ (∀ x ∈ W, T h x ∈ W) ∧ (∀ x ∉ W, T h x = x) := by
  choose P hm hp ho using C.lift
  let T := fun h : C.group => if h = 0 then (1 : Equiv.Perm Point) else P h.val
  refine ⟨T,by simp [T],?_⟩
  intro h
  by_cases he : h = 0
  · subst h
    simp only [T,ite_true]
    refine ⟨?_,fun x hx => hx,fun x _ => rfl⟩
    intro x hx y hy ha
    exact C.model.inj hx hy (by simpa using ha.symm)
  rw [show T h = P h.val from ite_eq_right he]
  exact ⟨hm _,hp _,ho _⟩

def bad (h : C.group) := W \ domain W g h.val

theorem few (h : C.group) : (C.bad h).card ≤ 220 := by
  rw [bad,card_sdiff_of_subset (show domain W g h.val ⊆ W from filter_subset _ _)]
  have := C.dense h.property
  omega

variable {T : C.group → Equiv.Perm Point}
  (ht : ∀ h, Shift W g h.val (T h) ∧ (∀ x ∈ W, T h x ∈ W) ∧ (∀ x ∉ W, T h x = x))
include ht

theorem maps (h : C.group) (x : Point) (hx : x ∈ S) : T h x ∈ S := by
  by_cases hw : x ∈ W
  · exact C.sub ((ht h).2.1 x hw)
  rwa [(ht h).2.2 x hw]

theorem path (h k : C.group) (x : Point)
    (hh : x ∉ C.bad h) (hk : x ∉ C.bad (h+k)) :
    T k (T h x) = T (h+k) x := by
  by_cases hw : x ∈ W
  · have ok (j : C.group) (hj : x ∉ C.bad j) : g (T j x) = g x + j.val :=
      (realized (ht j).1 (by_contra fun hn => hj (mem_sdiff.mpr ⟨hw,hn⟩))).2
    apply (ht k).1 _ ((ht h).2.1 _ hw) _ ((ht (h+k)).2.1 _ hw)
    rw [ok _ hk,ok _ hh,AddSubgroup.coe_add,add_assoc]
  rw [(ht h).2.2 _ hw,(ht k).2.2 _ hw,(ht (h+k)).2.2 _ hw]

theorem product (h k : C.group) :
    dist S (T k ∘ T h) (T (h+k)) ≤ 440 := by
  have sub : S.filter (fun x => T k (T h x) ≠ T (h+k) x) ⊆ C.bad h ∪ C.bad (h+k) := by
    intro x hx
    by_contra hn
    obtain ⟨hu,hv⟩ := not_or.mp (mt mem_union.mpr hn)
    exact (mem_filter.mp hx).2 (C.path ht _ _ _ hu hv)
  have := (card_le_card sub).trans (card_union_le _ _)
  exact this.trans (Nat.add_le_add (C.few h) (C.few (h+k)))

theorem commute (h k : C.group) :
    dist S (T k ∘ T h) (T h ∘ T k) ≤ 660 := by
  have sub : S.filter (fun x => T k (T h x) ≠ T h (T k x)) ⊆
      C.bad h ∪ C.bad k ∪ C.bad (h+k) := by
    intro x hx
    by_contra hn
    simp only [mem_union,not_or] at hn
    apply (mem_filter.mp hx).2
    rw [C.path ht h k x hn.1.1 hn.2,add_comm h k]
    exact (C.path ht k h x hn.1.2 (by rw [add_comm]; exact hn.2)).symm
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (C.few _) (C.few _))) (C.few _)))

theorem separated (h k : C.group) (hne : h ≠ k) :
    S.card ≤ dist S (T h) (T k) + 547 := by
  let D := S.filter fun x => T h x ≠ T k x
  have sub : W ⊆ D ∪ (C.bad h ∪ C.bad k) := by
    intro x hx
    by_contra hn
    simp only [D,mem_union,not_or,mem_filter,C.sub hx,true_and,not_not] at hn
    have eq (j : C.group) (hj : x ∉ C.bad j) : g (T j x) = g x + j.val :=
      (realized (ht j).1 (by_contra fun h => hj (mem_sdiff.mpr ⟨hx,h⟩))).2
    apply hne
    apply Subtype.ext
    apply add_left_cancel (a := g x)
    rw [← eq h hn.2.1,← eq k hn.2.2,hn.1]
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (C.bad h) (C.bad k)
  have := C.few h
  have := C.few k
  have := C.size
  change S.card ≤ D.card + 547
  omega

end Chart
#print axioms Chart.family
#print axioms Chart.product
#print axioms Chart.commute
#print axioms Chart.separated
end Orchard.RealRows.Translations
