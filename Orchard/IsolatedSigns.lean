import Orchard.SmallGrid
import Orchard.SmallDiagonal
import Orchard.Projection
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Compatible signs on isolated points

Fix any separating linear projection. The sign of the product of the
projected differences at an isolated point records its rank parity.
For two isolated points p and q, the third point on their line is a
positive combination of the two signed representatives up to scale.
The signs work simultaneously for every pair.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small
open KM

def orient (S : Finset Point) (t : ℝ) (p : Point) : ℝ :=
  ∏ a ∈ S.erase p, (Projection.coord t a - Projection.coord t p)

variable {S T : Finset Point} {p q r c a b x y : Point} {t u : ℝ}

theorem orient_ne (hi : Set.InjOn (Projection.coord t) ↑S) (hp : p ∈ S) :
    orient S t p ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro a ha
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  exact sub_ne_zero.mpr fun e => hne (hi ha hp e)

private theorem pencil_pos (hi : Set.InjOn (Projection.coord t) ↑S) (hp : p ∈ S)
    (hx : x ∈ S) (hxp : x ≠ p) (hyp : y ≠ p) (hyx : y ≠ x)
    (hl : y ∈ line p x) (ha : area a b p = 0) (hx' : area a b x ≠ 0) :
    0 < (Projection.coord t x - Projection.coord t p) * area a b x *
      ((Projection.coord t y - Projection.coord t p) * area a b y) := by
  obtain ⟨v,hv,_,h₁,h₂⟩ := ratio_of_third hxp.symm hl hyp hyx
  have he : Projection.coord t y - Projection.coord t p =
      v * (Projection.coord t x - Projection.coord t p) := by
    unfold Projection.coord
    linear_combination h₁ + t*h₂
  have hf : area a b y = v * area a b x := by
    simp only [area,wedge,vec] at ha ⊢
    linear_combination (1-v)*ha + (b.1-a.1)*h₂ - (b.2-a.2)*h₁
  have ht : Projection.coord t x - Projection.coord t p ≠ 0 :=
    sub_ne_zero.mpr fun e => hxp (hi hx hp e)
  rw [he,hf]
  convert sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hv ht) hx') using 1
  ring

private theorem off_pos (hi : Set.InjOn (Projection.coord t) ↑S)
    (hp : p ∈ isolated S) (hc : c ∈ off S p q)
    (ha : area a b p = 0) (he : ∀ x ∈ off S p q, area a b x ≠ 0) :
    0 < (∏ x ∈ off S p q, (Projection.coord t x - Projection.coord t p)) *
      (∏ x ∈ off S p q, area a b x) := by
  let T := off S p q
  let X := coord p q c
  have hX : Doubled T X := doubled_of_isolated hp (mem_off.mp hc).2
  have hmap : ∀ x ∈ T, X x ∈ T.image X := fun _ h => mem_image_of_mem _ h
  rw [← prod_mul_distrib,← prod_fiberwise_of_maps_to hmap]
  apply prod_pos
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp (hX _ hw)
  have hx : x ∈ T.filter fun v => X v = X w := by rw [hxy]; simp
  have hy : y ∈ T.filter fun v => X v = X w := by rw [hxy]; simp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have h₁ := (mem_off.mp hx).2
  have h₂ := (mem_off.mp hy).2
  have hl := (coord_eq_iff (mem_off.mp hc).2 h₁ h₂).mp (hy'.trans hx'.symm)
  rw [hxy,prod_pair hne]
  exact pencil_pos hi (mem_filter.mp hp).1 (mem_off.mp hx).1
    (fun e => h₁ (e.symm ▸ left_mem_line p q)) (fun e => h₂ (e.symm ▸ left_mem_line p q))
    hne.symm hl ha (he _ hx)

theorem isolated_axis_points (hp : p ∈ isolated S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hl : r ∈ line p q) :
    pointsOn S (line p q) = {p,q,r} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · exact insert_subset (mem_pointsOn.mpr ⟨(mem_filter.mp hp).1,left_mem_line _ _⟩)
      (insert_subset (mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩)
        (singleton_subset_iff.mpr (mem_pointsOn.mpr ⟨hr,hl⟩)))
  rw [(mem_tripleLines.mp (isolated_line hp hq hpq)).2]
  simp [hpq,hrp.symm,hrq.symm]

private theorem orient_split (hp : p ∈ isolated S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hl : r ∈ line p q) (t : ℝ) :
    orient S t p = (Projection.coord t q - Projection.coord t p) *
      ((Projection.coord t r - Projection.coord t p) *
      ∏ x ∈ off S p q, (Projection.coord t x - Projection.coord t p)) := by
  have he := isolated_axis_points hp hq hr hpq hrp hrq hl
  have hf : S.erase p = insert q (insert r (off S p q)) := by
    ext x
    have ht := Finset.ext_iff.mp he x
    simp only [mem_pointsOn,mem_insert,mem_singleton] at ht
    simp only [mem_erase,mem_insert,mem_off]
    have hs := (mem_filter.mp hp).1
    grind
  have h₁ : q ∉ insert r (off S p q) := by
    rw [mem_insert,mem_off]
    exact fun e => e.elim hrq.symm fun h => h.2 (right_mem_line _ _)
  have h₂ : r ∉ off S p q := fun h => (mem_off.mp h).2 hl
  rw [orient,hf,prod_insert h₁,prod_insert h₂]

theorem orient_compatible (hi : Set.InjOn (Projection.coord t) ↑S)
    (hp : p ∈ isolated S) (hq : q ∈ isolated S) (hr : r ∈ S) (hc : c ∈ off S p q)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hl : r ∈ line p q)
    (hu : u ≠ 0) (hv : 1-u ≠ 0)
    (h₁ : r.1 - p.1 = u * (q.1 - p.1)) (h₂ : r.2 - p.2 = u * (q.2 - p.2)) :
    0 < orient S t p * orient S t q * (u * (1-u)) := by
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have hc' : c ∈ off S q p := by rw [off_swap]; exact hc
  have hl' : r ∈ line q p := Classical.byContradiction fun h => outside_swap h hl
  have ha := off_pos hi hp hc (area_eq_zero.mpr (left_mem_line p q))
    (fun _ hx => mt area_eq_zero.mp (mem_off.mp hx).2)
  have hb := off_pos hi hq hc' (area_eq_zero.mpr (right_mem_line p q))
    (fun _ hx => mt area_eq_zero.mp (outside_swap (mem_off.mp hx).2))
  rw [off_swap S q p] at hb
  have hd := mul_pos ha hb
  rw [mul_mul_mul_comm] at hd
  have he := pos_of_mul_pos_left hd (mul_self_nonneg _)
  have hx : Projection.coord t r - Projection.coord t p =
      u * (Projection.coord t q - Projection.coord t p) := by
    unfold Projection.coord
    linear_combination h₁ + t*h₂
  have hy : Projection.coord t r - Projection.coord t q =
      (1-u) * (Projection.coord t p - Projection.coord t q) := by
    unfold Projection.coord
    linear_combination h₁ + t*h₂
  have hz : Projection.coord t q - Projection.coord t p ≠ 0 :=
    sub_ne_zero.mpr fun e => hpq (hi hp' hq' e.symm)
  rw [orient_split hp hq' hr hpq hrp hrq hl,orient_split hq hp' hr hpq.symm hrq hrp hl',
    off_swap S q p,hx,hy]
  convert mul_pos he (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hu hv)
    (pow_ne_zero 2 hz))) using 1
  ring

end Orchard.Small

#print axioms Orchard.Small.orient_compatible
