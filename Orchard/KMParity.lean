import Orchard.KMSector

/-!
# Parity distortion in a doubly occupied grid

Count points strictly to the right of b and points strictly above it.
Both counts are even. Their sum modulo two counts points on negative
slopes plus the two axis partners that pass the respective strict test.
In a proposed frame exactly one of the two partners passes.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def negative (T : Finset Point) (X Y : Point → ℝ) (b : Point) : Finset Point :=
  T.filter fun x => (X x - X b) * (Y x - Y b) < 0

variable {T S : Finset Point} {X Y : Point → ℝ} {u v p a b q x y : Point}

theorem Doubled.above (h : Doubled T X) (b : Point) :
    ((T.filter fun x => X b < X x).card) % 2 = 0 := by
  have he : Doubled (T.filter fun x => X b < X x) X := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [← h x hx]
    congr 1
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hx'⟩,h.2⟩⟩
  rw [he.count,Nat.mul_mod_left]

theorem Doubled.parity_break (hx : Doubled T X) (hy : Doubled T Y) (hb : b ∈ T)
    (h₁ : ∀ x ∈ T, x ≠ b → X x = X b → Y b < Y x)
    (h₂ : ∀ x ∈ T, x ≠ b → Y x = Y b → X x < X b) :
    (negative T X Y b).card % 2 = 1 := by
  have h₀ : (T.filter fun x => X x = X b ∧ x ≠ b).card = 1 := by
    have he : (T.filter fun x => X x = X b ∧ x ≠ b) =
        (T.filter fun x => X x = X b).erase b := by
      ext x
      simp only [mem_filter,mem_erase]
      tauto
    have hb' : b ∈ T.filter (fun x => X x = X b) := mem_filter.mpr ⟨hb,rfl⟩
    rw [he,card_erase_of_mem hb',hx b hb]
  have hc : (T.filter fun x => X b < X x).card + (T.filter fun x => Y b < Y x).card =
      (negative T X Y b).card + (T.filter fun x => X x = X b ∧ x ≠ b).card +
      2 * (T.filter fun x => X b < X x ∧ Y b < Y x).card := by
    simp only [negative,card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hxt
    by_cases e : x = b
    · simp [e]
    by_cases ex : X x = X b
    · have ey := h₁ x hxt e ex
      simp [e,ex,ey]
    by_cases ey : Y x = Y b
    · have ex' := h₂ x hxt e ey
      simp [ex,ey,ex'.not_gt]
    rcases lt_or_gt_of_ne ex with ex' | ex' <;> rcases lt_or_gt_of_ne ey with ey' | ey'
    · simp [ex,ex'.not_gt,ey'.not_gt,
        (mul_pos_of_neg_of_neg (sub_neg.mpr ex') (sub_neg.mpr ey')).not_gt]
    · simp [ex,ex'.not_gt,ey',mul_neg_of_neg_of_pos (sub_neg.mpr ex') (sub_pos.mpr ey')]
    · simp [ex,ex',ey'.not_gt,mul_neg_of_pos_of_neg (sub_pos.mpr ex') (sub_neg.mpr ey')]
    simp [ex,ex',ey',(mul_pos (sub_pos.mpr ex') (sub_pos.mpr ey')).not_gt]
  have hx' := hx.above b
  have hy' := hy.above b
  omega

theorem negative_transfer {x y u v : ℝ} (hn : x*y < 0) (hu : u ≠ 0) (he : x*v = y*u) :
    u*v < 0 := by
  have hh := mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hu)
  apply neg_of_mul_neg_left _ (sq_nonneg x)
  convert hh using 1
  linear_combination x*u*he

namespace Frame
variable (h : Frame S u v p a b q)
include h

theorem doubled : Doubled (off S u v) (pos u v p a) := by
  have hd := doubled_of_leaf (h.toMatching.leaf h.us) h.vs h.uv h.ho h.po
  intro x hx
  rw [← hd x hx]
  congr 1
  ext y
  rw [mem_filter,mem_filter,pos_eq_coord h.ao h.un]

theorem distinct (hx : x ∈ off S u v) (hy : y ∈ off S u v)
    (h₁ : pos u v p a x = pos u v p a y) (h₂ : pos v u p a x = pos v u p a y) :
    x = y := grid_inj h.po S hx hy
      (Prod.ext ((pos_eq_coord h.ao h.un).mp h₁) ((pos_eq_coord h.flip.ao h.flip.un).mp h₂))

theorem odd_negative (he : pos u v p a b ≤ pos v u p a b) :
    (negative (off S u v) (pos u v p a) (pos v u p a) b).card % 2 = 1 := by
  have hv := h.flip.doubled
  rw [off_swap S v u] at hv
  have hb := (mem_sdiff.mp h.B).1
  apply h.doubled.parity_break hv hb
  · intro x hx hn h₀
    have h₁ := h.axis_partner hx hn h₀
    apply lt_of_le_of_ne _ (fun e => hn (h.distinct hx hb h₀ e.symm))
    rw [h.height_vectors (mem_off.mp hx).2,h₀]
    have := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr he)
    linarith only [this]
  intro x hx hn h₀
  have hx' : x ∈ off S v u := by rw [off_swap S v u]; exact hx
  have h₁ := h.flip.axis_partner hx' hn h₀
  apply lt_of_le_of_ne _ (fun e => hn (h.distinct hx hb e h₀))
  rw [h.flip.height_vectors (mem_off.mp hx').2,h₀]
  have := mul_le_mul_of_nonpos_left h₁.le (sub_nonpos.mpr he)
  linarith only [this]

theorem pos_collinear (hx : x ∈ off S u v) (hy : y ∈ off S u v) (he : y ∈ line b x) :
    (pos u v p a x - pos u v p a b) * (pos v u p a y - pos v u p a b) =
      (pos v u p a x - pos v u p a b) * (pos u v p a y - pos u v p a b) := by
  have he' := (grid_collinear_iff h.po h.bo (mem_off.mp hx).2 (mem_off.mp hy).2).mpr
    (mem_line.mp he)
  simp only [Collinear,grid] at he'
  simp only [pos,value_axis,← sub_div,div_mul_div_comm,he',mul_comm (coord v u p a)]

theorem negative_line
    (hx : x ∈ negative (off S u v) (pos u v p a) (pos v u p a) b) :
    u ∉ line b x ∧ v ∉ line b x ∧ b ≠ x ∧ x ≠ a := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have hxo := (mem_off.mp hx).2
  have h₁ := sub_ne_zero.mp (left_ne_zero_of_mul hn.ne)
  have h₂ := sub_ne_zero.mp (right_ne_zero_of_mul hn.ne)
  have hu₀ := coord_ne_line h.po h.bo hxo (mt (pos_eq_coord h.ao h.un).mpr h₁)
  have hv₀ := coord_ne_line h.flip.po h.flip.bo (outside_swap hxo)
    (mt (pos_eq_coord h.flip.ao h.flip.un).mpr h₂)
  refine ⟨hu₀,hv₀,fun e => h₁ (e ▸ rfl), ?_⟩
  intro e
  subst x
  have ht : pos u v p a a = 1 := by
    apply div_self
    rw [value_ne h.ao,← area_ne_iff,area_cycle]; exact area_ne_iff.mpr h.un
  have ht' : pos v u p a a = 1 := by
    apply div_self
    rw [value_ne h.flip.ao,← area_ne_iff,area_cycle]; exact area_ne_iff.mpr h.flip.un
  rw [ht,ht'] at hn
  exact hn.not_ge (mul_nonneg (sub_nonneg.mpr (h.axis_strict h.B).2.le)
    (sub_nonneg.mpr (h.flip.axis_strict h.flip.B).2.le))

theorem negative_saturated
    (hx : x ∈ negative (off S u v) (pos u v p a) (pos v u p a) b)
    (hy : y ∈ (pointsOn S (line b x)).erase b) :
    y ∈ negative (off S u v) (pos u v p a) (pos v u p a) b := by
  obtain ⟨hu₀,hv₀,hbx,_⟩ := h.negative_line hx
  obtain ⟨hyb,hy⟩ := mem_erase.mp hy
  obtain ⟨hys,hyl⟩ := mem_pointsOn.mp hy
  have hyo : y ∈ off S u v := by
    refine mem_off.mpr ⟨hys,?_⟩
    intro hy'
    have h₂ := (mem_ordinaryLines.mp h.ho).2
    have h₃ : 2 < (pointsOn S (line u v)).card := two_lt_card.mpr
      ⟨u,mem_pointsOn.mpr ⟨h.us,left_mem_line _ _⟩,v,mem_pointsOn.mpr ⟨h.vs,right_mem_line _ _⟩,
        y,mem_pointsOn.mpr ⟨hys,hy'⟩,h.uv,fun e => hu₀ (e.symm ▸ hyl),fun e => hv₀ (e.symm ▸ hyl)⟩
    omega
  have he' := line_unique (l := line b x) ⟨_,_,hbx,rfl⟩ (left_mem_line _ _) hyl hyb.symm
  have hne : pos u v p a y ≠ pos u v p a b := by
    intro e
    have hm := (pos_eq_line h.po h.ao h.un h.bo (mem_off.mp hyo).2).mp e
    rw [he'] at hu₀
    exact area_ne_iff.mpr hu₀ (area_eq_zero.mpr hm)
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hyo,negative_transfer hn (sub_ne_zero.mpr hne)
    (h.pos_collinear hx hyo hyl)⟩

theorem even_negative :
    (negative (off S u v) (pos u v p a) (pos v u p a) b).card % 2 = 0 := by
  let T := negative (off S u v) (pos u v p a) (pos v u p a) b
  have hf (x : Point) (hx : x ∈ T) : (T.filter fun y => line b y = line b x).card = 2 := by
    obtain ⟨_,_,hbx,hxa⟩ := h.negative_line hx
    have he : (T.filter fun y => line b y = line b x) = (pointsOn S (line b x)).erase b := by
      ext y
      rw [mem_filter]
      constructor
      · rintro ⟨hy,he⟩
        exact mem_erase.mpr ⟨(h.negative_line hy).2.2.1.symm,mem_pointsOn.mpr
          ⟨(mem_off.mp (mem_filter.mp hy).1).1,he ▸ right_mem_line b y⟩⟩
      intro hy
      obtain ⟨hne,hm⟩ := mem_erase.mp hy
      exact ⟨h.negative_saturated hx hy, (line_unique (l := line b x) ⟨_,_,hbx,rfl⟩
        (left_mem_line _ _) (mem_pointsOn.mp hm).2 hne.symm).symm⟩
    have hxs := (mem_off.mp (mem_filter.mp hx).1).1
    have hba : line b a ∈ ordinaryLines S := by rw [flipped_line h.ab]; exact h.hf
    obtain ⟨r,hrs,hrb,hrx,hr⟩ := h.perfect.repeats h.bs h.as hba h.ab.symm hxs hbx hxa
    have h₃ : 2 < (pointsOn S (line b x)).card := two_lt_card.mpr
      ⟨b,mem_pointsOn.mpr ⟨h.bs,left_mem_line _ _⟩,x,mem_pointsOn.mpr ⟨hxs,right_mem_line _ _⟩,
        r,mem_pointsOn.mpr ⟨hrs,hr⟩,hbx,hrb.symm,hrx.symm⟩
    have h₄ : (pointsOn S (line b x)).card < 4 := by
      by_contra! hc
      have hd : line b x ∈ highLines S := mem_highLines.mpr ⟨⟨_,_,hbx,rfl⟩,hc⟩
      simp [h.small] at hd
    rw [he,card_erase_of_mem (mem_pointsOn.mpr ⟨h.bs,left_mem_line _ _⟩)]
    omega
  have hc : T.card = (T.image (line b)).card * 2 := by
    rw [card_eq_sum_card_image (line b) T]
    apply sum_const_nat
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact hf _ hx
  change T.card % 2 = 0
  omega

theorem impossible : False := by
  rcases le_total (pos u v p a b) (pos v u p a b) with e | e
  · exact zero_ne_one (h.even_negative.symm.trans (h.odd_negative e))
  exact zero_ne_one (h.flip.even_negative.symm.trans (h.flip.odd_negative e))

end Frame
end Orchard.KM

#print axioms Orchard.KM.Frame.odd_negative
#print axioms Orchard.KM.Frame.even_negative
#print axioms Orchard.KM.Frame.impossible
