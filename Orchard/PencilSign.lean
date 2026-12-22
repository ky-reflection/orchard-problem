import Orchard.FibreSlot

/-!
# Two classes of directions in a pencil

At a point r of even ordinary degree, multiply the oriented areas of
the rays to its ordinary neighbours, relative to a third-point ray.
Equal signs on two triple rays mean that sending the first to infinity
places the second in an aligned slot. This uses only the order of
the singleton directions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S : Finset Point} {p q r c a b : Point} {u : ℝ} {m : ℕ}

def pencilWeight (S : Finset Point) (r p : Point) :=
  ∏ y ∈ defectNeighbors S r, area r p y

theorem pencilWeight_ne (hrp : r ≠ p) (hl : line r p ∈ tripleLines S) :
    pencilWeight S r p ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro y hy he
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hf := line_unique (l := line r p) ⟨_,_,hrp,rfl⟩ (left_mem_line _ _)
    (area_eq_zero.mp he) (mem_erase.mp hy).1.symm
  exact hy' (hf ▸ hl)

private theorem product_sign {α : Type} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    0 < ∏ x ∈ s, f x ↔ (s.filter fun x => f x < 0).card % 2 = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne := hf a (mem_insert_self _ _)
    have hrest : ∀ x ∈ s, f x ≠ 0 := fun _ hx => hf _ (mem_insert_of_mem hx)
    have hn := prod_ne_zero_iff.mpr hrest
    specialize ih hrest
    rw [prod_insert ha,filter_insert]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [ite_eq_left h,card_insert_of_notMem (fun he => ha (mem_filter.mp he).1)]
      rw [mul_pos_iff,or_iff_right (fun he => h.not_gt he.1),and_iff_right h]
      have hh : (∏ x ∈ s, f x) < 0 ↔ ¬ 0 < ∏ x ∈ s, f x :=
        ⟨fun e => e.not_gt,fun e => (not_lt.mp e).lt_of_ne hn⟩
      rw [hh,ih]
      omega
    rw [ite_eq_right h.not_gt,mul_pos_iff,or_iff_left (fun he => h.not_gt he.1),
      and_iff_right h,ih]

namespace ArcGrid
variable (g : ArcGrid S p q r c u m)
include g
local notation "T" => off S p q
local notation "Z" => (axisX p q c u + axisY p q c u)

theorem line_left : line r p ∈ tripleLines S := by
  rw [← line_unique (mem_tripleLines.mp (isolated_line g.left g.second g.ne)).1
    (mem_pointsOn.mp g.blocker).2 (left_mem_line _ _) g.rp]
  exact isolated_line g.left g.second g.ne

theorem fibre_size (ha : a ∈ T) :
    ((off S p q).filter fun b => Z b = Z a).card + 1 = (pointsOn S (line r a)).card := by
  rw [diagonal_eq,diagonal_fibre (mem_pointsOn.mp g.blocker).2 g.rq
    (mem_off.mp g.third).2 ha g.first_eq g.second_eq]
  exact card_erase_add_one (mem_pointsOn.mpr ⟨(mem_pointsOn.mp g.blocker).1,left_mem_line _ _⟩)

theorem singles_eq : singles T Z = defectNeighbors S r := by
  have hr := (mem_pointsOn.mp g.blocker).1
  rw [defectNeighbors_eq_ordinary hr g.small]
  ext a
  rw [singles,partners,mem_filter,mem_filter]
  constructor
  · rintro ⟨ha,he⟩
    have hne : a ≠ r := fun e => (mem_off.mp ha).2 (e.symm ▸ (mem_pointsOn.mp g.blocker).2)
    have := g.fibre_size ha
    exact ⟨mem_erase.mpr ⟨hne,(mem_off.mp ha).1⟩,
      mem_ordinaryLines.mpr ⟨⟨_,_,hne.symm,rfl⟩,by omega⟩⟩
  rintro ⟨ha,hl⟩
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have hc := (mem_ordinaryLines.mp hl).2
  have ha' : a ∈ T := by
    refine mem_off.mpr ⟨ha,?_⟩
    intro he
    have hh := line_unique (l := line p q) ⟨_,_,g.ne,rfl⟩ (mem_pointsOn.mp g.blocker).2 he hne.symm
    rw [← hh,(mem_tripleLines.mp (isolated_line g.left g.second g.ne)).2] at hc
    contradiction
  have := g.fibre_size ha'
  exact ⟨ha',by omega⟩

private theorem pencil_difference (ha : a ∈ T) (hb : b ∈ T) :
    (Z b - Z a) * area r p b = (u * area p c q / area a p q) * area r a b := by
  have ha' := (mem_off.mp ha).2
  have hb' := (mem_off.mp hb).2
  have hx := coord_diff ha' hb' c
  have hy := coord_diff (outside_swap ha') (outside_swap hb') c
  rw [area_swap a q p, area_swap b q p, neg_mul_neg, area_cycle q c p,
    area_cycle c p q, area_swap p q c] at hy
  have hi : (1-u)*area a p b + u*area a q b = area a r b := by
    simp only [area,wedge,vec]
    linear_combination -(b.2-a.2)*g.first_eq + (b.1-a.1)*g.second_eq
  have hd : (Z b - Z a) * (area a p q * area b p q) = area p c q * area a r b := by
    rw [diagonal_eq]
    unfold diagonal
    rw [← hi]
    linear_combination (1-u)*hx - u*hy
  have hr : area r p b = -u * area b p q := by
    simp only [area,wedge,vec]
    linear_combination -(b.2-p.2)*g.first_eq + (b.1-p.1)*g.second_eq
  rw [area_swap a r b,← area_cycle r a b] at hd
  rw [hr]
  apply mul_left_cancel₀ (area_ne_iff.mpr ha')
  rw [← mul_assoc _ (_/_) _,mul_div_cancel₀ _ (area_ne_iff.mpr ha')]
  linear_combination -u*hd

theorem pencil_alignment (ha : a ∈ T) (hl : line r a ∈ tripleLines S)
    (he : (0 < pencilWeight S r p) = (0 < pencilWeight S r a)) :
    below T Z a % 2 = 0 := by
  have hr := (mem_pointsOn.mp g.blocker).1
  have hra : r ≠ a := fun e => (mem_off.mp ha).2 (e ▸ (mem_pointsOn.mp g.blocker).2)
  have hn := pencilWeight_ne g.rp g.line_left
  have hn' := pencilWeight_ne hra hl
  have hw : 0 < pencilWeight S r p * pencilWeight S r a := by
    by_cases h : 0 < pencilWeight S r p
    · exact mul_pos h (he ▸ h)
    have h' : ¬ 0 < pencilWeight S r a := he ▸ h
    exact mul_pos_of_neg_of_neg ((not_lt.mp h).lt_of_ne hn) ((not_lt.mp h').lt_of_ne hn')
  let N := defectNeighbors S r
  let k := u * area p c q / area a p q
  have hf : (∏ b ∈ N, (Z b - Z a)) * pencilWeight S r p = k^N.card * pencilWeight S r a := by
    have hs : N ⊆ T := by rw [show N = _ from g.singles_eq.symm]; exact filter_subset _ _
    unfold pencilWeight
    rw [← prod_mul_distrib,← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun _ hb => g.pencil_difference ha (hs hb)
  have hc : area p c q ≠ 0 := by
    rw [area_swap,neg_ne_zero]
    exact mt area_eq_zero.mp (mem_off.mp g.third).2
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero g.nonzero hc) (area_ne_iff.mpr (mem_off.mp ha).2)
  have heven : N.card = 2*(N.card/2) := by
    have h := degree_parity hr
    have := g.size
    have := off_card S p q
    have := (mem_tripleLines.mp (isolated_line g.left g.second g.ne)).2
    change N.card % 2 = _ at h
    omega
  have hk' : 0 < k^N.card := by
    rw [heven,pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hk) _
  have hp : 0 < ∏ b ∈ N, (Z b - Z a) := by
    apply pos_of_mul_pos_left _ (mul_self_nonneg (pencilWeight S r p))
    rw [← mul_assoc,hf,mul_assoc,mul_comm (pencilWeight S r a)]
    exact mul_pos hk' hw
  have hp' := (product_sign N (fun b => Z b - Z a) (prod_ne_zero_iff.mp hp.ne')).mp hp
  rw [singles_parity (fun _ => g.fibres),g.singles_eq]
  simpa only [sub_neg] using hp'

end ArcGrid
end Orchard.Wiring

#print axioms Orchard.Wiring.ArcGrid.singles_eq
#print axioms Orchard.Wiring.ArcGrid.pencil_alignment
