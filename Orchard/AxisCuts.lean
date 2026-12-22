import Orchard.AxisSectors
import Orchard.BinaryBounds

/-!
# Ordinary lines as binary cuts of the isolated points

The sign on each side of an ordinary line is corrected by the
simultaneous orientation of the isolated representatives. Two
corrected signs agree exactly when the line crosses the outer
sector of their chart. The remaining lines therefore pay for the two inner sectors
and every ordinary line through the third axis point.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM Small Binary

variable {S : Finset Point} {p q r c a b : Point} {l : Set Point} {t u : ℝ} {m : ℕ}

private theorem axis_product (ha : a ∉ line p q) (hb : b ∉ line p q)
    (c : Point) (u : ℝ) :
    (axisX p q c u b - axisX p q c u a) * (axisY p q c u b - axisY p q c u a) *
      (area a p q * area b p q)^2 =
    (u*(1-u)) * (area a b p * area a b q) * (area p c q)^2 := by
  have hx := coord_diff ha hb c
  have hy := coord_diff (outside_swap ha) (outside_swap hb) c
  rw [area_swap a q p,area_swap b q p,neg_mul_neg,area_cycle q c p,
    area_cycle c p q,area_swap p q c] at hy
  rw [area_swap a p b] at hx
  rw [area_swap a q b] at hy
  unfold axisX axisY
  rw [← mul_sub,← mul_sub]
  calc
    _ = ((1-u)*(-u)) *
        (((coord p q c b - coord p q c a) * (area a p q * area b p q)) *
         ((coord q p c b - coord q p c a) * (area a p q * area b p q))) := by ring
    _ = _ := by rw [hx,hy]; ring

private theorem product_of_agreement {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : (0 < x) = (0 < y)) : 0 < x*y := by
  by_cases hp : 0 < x
  · exact mul_pos hp (he ▸ hp)
  have hq : ¬ 0 < y := he ▸ hp
  exact mul_pos_of_neg_of_neg ((not_lt.mp hp).lt_of_ne hx) ((not_lt.mp hq).lt_of_ne hy)

def signSide (S : Finset Point) (t : ℝ) (f g : Set Point → Point)
    (l : Set Point) (p : Point) := 0 < orient S t p * area (f l) (g l) p

def Frames (S : Finset Point) (f g : Set Point → Point) : Prop :=
  ∀ l ∈ ordinaryLines S, f l ∈ S ∧ g l ∈ S ∧ line (f l) (g l) = l

theorem frames (S : Finset Point) : ∃ f g, Frames S f g := by
  have h (l : Set Point) : ∃ a b, l ∈ ordinaryLines S → a ∈ S ∧ b ∈ S ∧ line a b = l := by
    by_cases hl : l ∈ ordinaryLines S
    · obtain ⟨hi,hc⟩ := mem_ordinaryLines.mp hl
      obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
      exact ⟨a,b,fun _ => ⟨(mem_pointsOn.mp ha).1,(mem_pointsOn.mp hb).1,
        (line_unique hi (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 hne).symm⟩⟩
    exact ⟨(0,0),(0,0),fun e => False.elim (hl e)⟩
  choose f g hf using h
  exact ⟨f,g,hf⟩

namespace ArcGrid
variable (h : ArcGrid S p q r c u m)
include h
local notation "T" => off S p q
local notation "X" => axisX p q c u
local notation "Y" => axisY p q c u

theorem same_side (hi : Set.InjOn (Projection.coord t) ↑S)
    (ha : a ∈ S) (hb : b ∈ S) (hl : line a b ∈ ordinaryLines S)
    (he : (0 < orient S t p * area a b p) = (0 < orient S t q * area a b q)) :
    line a b ∈ outerSector T X Y := by
  have hp := isolated_off_ordinary h.left hl
  have hq := isolated_off_ordinary h.right hl
  have hu := orient_compatible hi h.left h.right (mem_pointsOn.mp h.blocker).1 h.third
    h.ne h.rp h.rq (mem_pointsOn.mp h.blocker).2 h.nonzero h.nonunit h.first_eq h.second_eq
  have hv := product_of_agreement
    (mul_ne_zero (orient_ne hi h.first) (mt area_eq_zero.mp hp))
    (mul_ne_zero (orient_ne hi h.second) (mt area_eq_zero.mp hq)) he
  have hw : 0 < (u*(1-u)) * (area a b p * area a b q) := by
    apply pos_of_mul_pos_right _ (sq_nonneg (orient S t p * orient S t q))
    convert mul_pos hu hv using 1
    ring
  have hr : r ∉ line a b := by
    intro h'
    have he' : (1-u)*area a b p + u*area a b q = area a b r := by
      simp only [area,wedge,vec]
      linear_combination (b.2-a.2)*h.first_eq - (b.1-a.1)*h.second_eq
    rw [area_eq_zero.mpr h'] at he'
    have hpos : 0 < ((1-u)*area a b p) * (u*area a b q) := by
      convert hw using 1
      ring
    rw [eq_neg_of_add_eq_zero_left he',neg_mul] at hpos
    exact hpos.not_ge (neg_nonpos.mpr (mul_self_nonneg _))
  have hs := h.finite_of_avoids hp hq hr
  have ha' := hs (mem_pointsOn.mpr ⟨ha,left_mem_line _ _⟩)
  have hb' := hs (mem_pointsOn.mpr ⟨hb,right_mem_line _ _⟩)
  have hf : line a b ∈ ordinaryLines T := by
    rw [mem_ordinaryLines,← h.points_of_avoids hp hq hr]
    exact mem_ordinaryLines.mp hl
  refine mem_filter.mpr ⟨hf,a,ha',b,hb',?_,rfl⟩
  have hc : area p c q ≠ 0 := by
    rw [area_swap,neg_ne_zero]
    exact mt area_eq_zero.mp (mem_off.mp h.third).2
  have hx := mul_pos hw (sq_pos_of_ne_zero hc)
  rw [← axis_product (mem_off.mp ha').2 (mem_off.mp hb').2] at hx
  have hpos := pos_of_mul_pos_left hx (sq_nonneg _)
  simp only [Inv,Pi.neg_apply]
  linarith only [hpos]

theorem side_of_outer (hi : Set.InjOn (Projection.coord t) ↑S)
    (ha : a ∈ S) (hb : b ∈ S) (hl : line a b ∈ outerSector T X Y) :
    (0 < orient S t p * area a b p) = (0 < orient S t q * area a b q) := by
  have hu := orient_compatible hi h.left h.right (mem_pointsOn.mp h.blocker).1 h.third
    h.ne h.rp h.rq (mem_pointsOn.mp h.blocker).2 h.nonzero h.nonunit h.first_eq h.second_eq
  have hs : line a b ∈ outerSector T X Y ∪ toDiagonal T X Y ∪ fromDiagonal T X Y :=
    mem_union_left _ (mem_union_left _ hl)
  rw [h.sectors,mem_filter] at hs
  have hw := h.finite_of_avoids (isolated_off_ordinary h.left hs.1)
    (isolated_off_ordinary h.right hs.1) hs.2
  have ha' := hw (mem_pointsOn.mpr ⟨ha,left_mem_line _ _⟩)
  have hb' := hw (mem_pointsOn.mpr ⟨hb,right_mem_line _ _⟩)
  have hab : a ≠ b := by
    intro e
    exact hs.2 (by simp [e,Collinear])
  obtain ⟨_,x,hx,y,hy,hxy,he⟩ := mem_filter.mp hl
  have hv := h.chart.opposite.all_inv hx hy hxy
    (show a ∈ pointsOn T (line x y) from mem_pointsOn.mpr ⟨ha',he.symm ▸ left_mem_line _ _⟩)
    (show b ∈ pointsOn T (line x y) from mem_pointsOn.mpr ⟨hb',he.symm ▸ right_mem_line _ _⟩) hab
  simp only [Inv,Pi.neg_apply] at hv
  have hm : 0 < (X b - X a) * (Y b - Y a) := by linarith only [hv]
  have hd := mul_ne_zero (area_ne_iff.mpr (mem_off.mp ha').2)
    (area_ne_iff.mpr (mem_off.mp hb').2)
  have ht := mul_pos hm (sq_pos_of_ne_zero hd)
  rw [axis_product (mem_off.mp ha').2 (mem_off.mp hb').2] at ht
  have ht' := pos_of_mul_pos_left ht (sq_nonneg _)
  have hpos : 0 < (orient S t p * area a b p) * (orient S t q * area a b q) := by
    apply pos_of_mul_pos_left _ (sq_nonneg (u*(1-u)))
    convert mul_pos hu ht' using 1
    ring
  rcases mul_pos_iff.mp hpos with h|h
  · exact propext (iff_of_true h.1 h.2)
  exact propext (iff_of_false h.1.not_gt h.2.not_gt)

theorem cut_eq {f g : Set Point → Point}
    (hi : Set.InjOn (Projection.coord t) ↑S) (hf : Frames S f g) :
    innerCount T X Y + (incidentLines S r 2).card =
      (changes (ordinaryLines S) (signSide S t f g) p q).card := by
  let P := signSide S t f g
  have hs : ((ordinaryLines S).filter fun l => ¬ P l p ≠ P l q) = outerSector T X Y := by
    ext l
    rw [mem_filter]
    constructor
    · rintro ⟨hl,he⟩
      obtain ⟨ha,hb,heq⟩ := hf _ hl
      rw [← heq]
      exact h.same_side hi ha hb (heq.symm ▸ hl) (not_not.mp he)
    intro hl
    have hw : l ∈ outerSector T X Y ∪ toDiagonal T X Y ∪ fromDiagonal T X Y :=
      mem_union_left _ (mem_union_left _ hl)
    rw [h.sectors,mem_filter] at hw
    obtain ⟨ha,hb,heq⟩ := hf _ hw.1
    exact ⟨hw.1,not_not.mpr (h.side_of_outer hi ha hb (heq.symm ▸ hl))⟩
  have hd := card_filter_add_card_filter_not (s := ordinaryLines S) (fun l => P l p ≠ P l q)
  rw [hs] at hd
  have := h.ordinary_count
  change _ = ((ordinaryLines S).filter fun l => P l p ≠ P l q).card
  omega

end ArcGrid

theorem short_axis {I : Finset Point} (hn : S.card = 2*m+3) (hm : 0 < m)
    (hh : highLines S = ∅) (hs : I ⊆ isolated S) (hi : 1 < I.card) :
    ∃ p ∈ I, ∃ q ∈ I, ∃ r c u, ArcGrid S p q r c u m ∧
      I.card * (I.card-1) * (innerCount (off S p q) (axisX p q c u) (axisY p q c u) +
        (incidentLines S r 2).card) ≤ (ordinaryLines S).card * (I.card*I.card/2) := by
  obtain ⟨t,ht⟩ := Projection.separating S
  obtain ⟨f,g,hf⟩ := frames S
  obtain ⟨p,hp,q,hq,hne,hc⟩ := short_pair I (ordinaryLines S) (signSide S t f g) hi
  obtain ⟨r,c,u,h⟩ := arc_grid hn hm hh (hs hp) (hs hq) hne
  exact ⟨p,hp,q,hq,r,c,u,h,(Nat.mul_le_mul_left _ (h.cut_eq ht hf).le).trans hc⟩

end Orchard.Wiring

#print axioms Orchard.Wiring.ArcGrid.same_side
#print axioms Orchard.Wiring.ArcGrid.cut_eq
#print axioms Orchard.Wiring.short_axis
