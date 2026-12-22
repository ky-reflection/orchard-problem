import Orchard.SeparationSigns
import Orchard.KMGeometry
import Orchard.Projection
import Orchard.WiringEnumeration
import Mathlib.Tactic.FieldSimp

/-!
# Short signed separation in the real plane

Take any seven distinct points and place the last one at infinity.
In the resulting coordinates each cutter, normalized to be positive
at that point, has a common vertical coefficient. Parallel rays from
the last point give ties in the horizontal order and are allowed.

The proof works for any signs assigned to the points. A cutter is
an indexed real line avoiding all the selected points. Repetitions
in the family of cutters are allowed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Separation
open KM Wiring Projection

variable {α : Type} {L : Finset α} {I : Finset Point} {t : ℝ} {p a b q : Point}

private theorem place_last (hi : Set.InjOn (Projection.coord t) ↑I)
    (hc : I.card = 7) (hp : p ∈ I) :
    ∃ v : ℕ → Point, v 6 = p ∧ (∀ i < 7, v i ∈ I) ∧
      (∀ i < 7, ∀ j < 7, v i = v j → i = j) ∧
      (∀ i j, i < j → j < 6 → slope t p (v i) ≤ slope t p (v j)) := by
  have hs : Separates (I.erase p) (slope t p) (Projection.coord t) :=
    fun _ ha _ hb _ h => hi (mem_erase.mp ha).2 (mem_erase.mp hb).2 h
  have ht : (I.erase p).card = 6 := by rw [card_erase_of_mem hp,hc]
  obtain ⟨w,hw⟩ := hs.indexed (card_pos.mp (by omega))
  have ha (i : ℕ) (h : i < 6) := mem_erase.mp (hw.inside i (by omega))
  refine ⟨fun i => if i = 6 then p else w i,by simp,?_,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact hp
    exact (ha i (by omega)).2
  · intro i hi j hj he
    dsimp only at he
    split_ifs at he with h₁ h₂ h₂
    · omega
    · exact False.elim ((ha j (by omega)).1 he.symm)
    · exact False.elim ((ha i (by omega)).1 he)
    exact hw.inject (by omega) (by omega) he
  intro i j hij hj
  simp only [ite_eq_right (by omega : i ≠ 6),ite_eq_right (by omega : j ≠ 6)]
  rcases (hw.order _ (by omega) _ (by omega)).mpr hij with h|h
  · exact h.le
  exact h.1.le

private theorem affine_test (hp : area a b p ≠ 0)
    (hq : Projection.coord t q - Projection.coord t p ≠ 0) :
    area a b q / (area a b p * (Projection.coord t q - Projection.coord t p)) =
    1 / (Projection.coord t q - Projection.coord t p) +
    ((b.1-a.1) + t*(b.2-a.2)) / area a b p * slope t p q +
      (-(b.2-a.2)) / area a b p := by
  unfold Projection.slope
  field_simp
  simp only [area,wedge,vec,Projection.coord]
  ring

theorem plane_distance (u : Point → ℝ) (f g : α → Point)
    (hc : 7 ≤ I.card) (hu : ∀ p ∈ I, u p ≠ 0)
    (ha : ∀ l ∈ L, ∀ p ∈ I, p ∉ line (f l) (g l)) :
    ∃ p ∈ I, ∃ q ∈ I, p ≠ q ∧
      (8 * (Binary.changes L (fun l z => 0 < u z * area (f l) (g l) z) p q).card ≤ 3*L.card ∨
        5*L.card ≤ 8 * (Binary.changes L (fun l z => 0 < u z * area (f l) (g l) z) p q).card) := by
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq hc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨t,ht⟩ := separating J
  obtain ⟨v,hp',hm,hi,hx⟩ := place_last ht hc hp
  let D (i : ℕ) := if i = 6 then 1 else Projection.coord t (v i) - Projection.coord t p
  let A (l : α) := area (f l) (g l)
  let F (l : α) (i : ℕ) := A l (v i) / (A l p * D i)
  let X (i : ℕ) := slope t p (v i)
  let Y (i : ℕ) := 1 / D i
  let a (l : α) := (((g l).1-(f l).1) + t*((g l).2-(f l).2)) / A l p
  let b (l : α) := (-((g l).2-(f l).2)) / A l p
  let P (l : α) (i : ℕ) := 0 < u (v i) * A l (v i)
  let U (i : ℕ) := u (v i) * D i
  let V (l : α) := A l p
  have hd (i : ℕ) (hh : i < 7) : D i ≠ 0 := by
    unfold D
    split
    · exact one_ne_zero
    exact sub_ne_zero.mpr fun he => by
      have := hi i hh 6 (by decide) ((ht (hm i hh) hp he).trans hp'.symm)
      omega
  have hv (l : α) (hl : l ∈ L) : V l ≠ 0 :=
    mt area_eq_zero.mp (ha l hl p (hj hp))
  have hf (l : α) (hl : l ∈ L) (i : ℕ) (hh : i < 6) :
      F l i = Y i + a l * X i + b l := by
    have hh' := hd i (by omega)
    simp only [D,ite_eq_right (by omega : i ≠ 6)] at hh'
    simpa only [F,Y,a,X,b,A,D,ite_eq_right (by omega : i ≠ 6)] using
      affine_test (a:=f l) (b:=g l) (hv l hl) hh'
  have hf' (l : α) (hl : l ∈ L) : F l 6 = 1 := by
    simp only [F,hp',D,ite_true,mul_one]
    exact div_self (hv l hl)
  have hn (l : α) (hl : l ∈ L) (i : ℕ) (hh : i < 7) : F l i ≠ 0 :=
    div_ne_zero (mt area_eq_zero.mp (ha l hl _ (hj (hm i hh))))
      (mul_ne_zero (hv l hl) (hd i hh))
  have hw (i : ℕ) (hh : i < 7) : U i ≠ 0 :=
    mul_ne_zero (hu _ (hj (hm i hh))) (hd i hh)
  have hs (l : α) (hl : l ∈ L) (i : ℕ) (hh : i < 7) :
      P l i ↔ 0 < U i * V l * F l i := by
    have he : U i * V l * F l i = u (v i) * A l (v i) := by
      have h₁ : A l p ≠ 0 := hv l hl
      have h₂ := hd i hh
      unfold F U V
      field_simp
    rw [he]
  obtain ⟨i,j,h₁,h₂,hij,h⟩ := projective_distance P U V (X:=X) hx hf hf' hn hw hv hs
  exact ⟨v i,hj (hm i h₁),v j,hj (hm j h₂),fun he => hij (hi _ h₁ _ h₂ he),h⟩

end Orchard.Separation

#print axioms Orchard.Separation.plane_distance
