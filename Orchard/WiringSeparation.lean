import Orchard.WiringBudget

/-!
# A real separation bound for every ordinary edge joining leaves

For 2m+2 points with no higher multiplicities, fix an ordinary edge
pq whose endpoints have ordinary degree one. Among all other ordinary
lines at least m/2 meet the open segment pq, and at least m/2 miss it.
The assertion applies to any positive m, with no surplus assumption.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S T : Finset Point} {X Y : Point → ℝ} {m : ℕ} {p q a b c : Point}
  {l : Set Point}

def OpenHit (p q : Point) (l : Set Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2) ∈ l

theorem affine_root {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*u+t*v = 0) ↔ u*v < 0 := by
  constructor
  · rintro ⟨t,ht,ht',he⟩
    have hs := sub_pos.mpr ht'
    rcases lt_or_gt_of_ne hu with h₁|h₁ <;> rcases lt_or_gt_of_ne hv with h₂|h₂
    · have := add_neg (mul_neg_of_pos_of_neg hs h₁) (mul_neg_of_pos_of_neg ht h₂)
      exact False.elim (this.ne he)
    · exact mul_neg_of_neg_of_pos h₁ h₂
    · exact mul_neg_of_pos_of_neg h₁ h₂
    have := add_pos (mul_pos hs h₁) (mul_pos ht h₂)
    exact False.elim (this.ne' he)
  intro he
  have hn : u-v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at he
    exact (mul_self_nonneg v).not_gt he
  refine ⟨u/(u-v),?_,?_,?_⟩
  · rcases mul_neg_iff.mp he with h|h
    · exact div_pos h.1 (by linarith)
    exact div_pos_of_neg_of_neg h.1 (by linarith)
  · rcases mul_neg_iff.mp he with h|h
    · rw [div_lt_iff₀ (by linarith : 0 < u-v)]
      linarith
    rw [div_lt_iff_of_neg (by linarith : u-v < 0)]
    linarith
  linear_combination -(div_mul_cancel₀ u hn)

theorem openHit_iff (hp : p ∉ line a b) (hq : q ∉ line a b) :
    OpenHit p q (line a b) ↔ area a b p * area a b q < 0 := by
  have hm (t : ℝ) : area a b ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2) =
      (1-t)*area a b p + t*area a b q := by
    simp only [area,wedge,vec]
    ring
  simp only [OpenHit,← area_eq_zero,hm]
  exact affine_root (mt area_eq_zero.mp hp) (mt area_eq_zero.mp hq)

theorem signed_product (ha : a ∉ line p q) (hb : b ∉ line p q) (c : Point) :
    ((coord p q c b - coord p q c a)*(coord q p c b - coord q p c a)) *
      (area a p q * area b p q)^2 = -(area p c q)^2 * (area a b p * area a b q) := by
  have hy := coord_diff (outside_swap ha) (outside_swap hb) c
  rw [area_swap a q p,area_swap b q p,neg_mul_neg,area_cycle q c p,
    area_cycle c p q,area_swap p q c,area_swap a q b] at hy
  rw [pow_two,mul_mul_mul_comm (_-_) (_-_) (_*_) (_*_),coord_diff ha hb,
    hy,area_swap a p b]
  ring

theorem sector_hit (ha : a ∉ line p q) (hb : b ∉ line p q) (hc : c ∉ line p q)
    (hp : p ∉ line a b) (hq : q ∉ line a b) :
    Inv (-(coord p q c)) (coord q p c) a b ↔ OpenHit p q (line a b) := by
  have h₁ := sq_pos_of_ne_zero (mul_ne_zero (area_ne_iff.mpr ha) (area_ne_iff.mpr hb))
  have h₂ : 0 < (area p c q)^2 := by
    rw [area_swap,neg_sq,← area_cycle]
    exact sq_pos_of_ne_zero (area_ne_iff.mpr hc)
  rw [openHit_iff hp hq]
  simp only [Inv,Pi.neg_apply,neg_sub_neg,← neg_sub (coord p q c b) (coord p q c a),neg_mul,
    neg_lt_zero]
  rw [← mul_pos_iff_of_pos_right h₁,signed_product ha hb,neg_mul,neg_pos]
  simp [mul_neg_iff,h₂,h₂.not_gt]

theorem ExactChart.balance (h : ExactChart S T X Y) (ht : T.card = 2*m)
    (hm : 0 < m) (hi : Separates T X Y) (hx : Twice T X) (hy : Twice T Y) :
    m ≤ 2 * (crossings S T X Y 2).card := by
  obtain ⟨v,hv⟩ := hi.indexed (card_pos.mp (by omega))
  obtain ⟨q,hq⟩ := h.sortable.schedule (active_start T X Y) hv
  have hb := hq.budget ht hy
  rw [hv.start ht hx] at hb
  omega

namespace LeafGrid
variable (g : LeafGrid S p q c m)
include g

theorem hit_lines :
    crossings S (off S p q) (-(coord p q c)) (coord q p c) 2 =
      ((ordinaryLines S).erase (line p q)).filter (OpenHit p q) := by
  ext l
  rw [mem_filter,mem_erase]
  constructor
  · rintro hl
    obtain ⟨hl,a,ha,b,hb,he,rfl⟩ := mem_filter.mp hl
    have hn : line a b ≠ line p q := fun e => (mem_off.mp ha).2 (e ▸ left_mem_line a b)
    have ho := g.outside_edge hl hn
    exact ⟨⟨hn,hl⟩,(sector_hit (mem_off.mp ha).2 (mem_off.mp hb).2 (mem_off.mp g.third).2
      ho.1 ho.2).mp he⟩
  rintro ⟨⟨hn,hl⟩,hh⟩
  obtain ⟨hp,hq⟩ := g.outside_edge hl hn
  have hs := g.finite_of_avoids hp hq
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp
    (show 1 < (pointsOn S l).card by rw [(mem_ordinaryLines.mp hl).2]; decide)
  have he := line_unique (mem_ordinaryLines.mp hl).1 (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 hab
  refine mem_filter.mpr ⟨hl,a,hs ha,b,hs hb,?_,he.symm⟩
  subst l
  exact (sector_hit (mem_off.mp (hs ha)).2 (mem_off.mp (hs hb)).2
    (mem_off.mp g.third).2 hp hq).mpr hh

theorem balance (hm : 0 < m) :
    m ≤ 2 * (((ordinaryLines S).erase (line p q)).filter (OpenHit p q)).card ∧
    m ≤ 2 * (((ordinaryLines S).erase (line p q)).filter (fun l => ¬ OpenHit p q l)).card := by
  have hi : Separates (off S p q) (coord p q c) (coord q p c) :=
    fun _ ha _ hb he hf => g.distinct ha hb (Prod.ext he hf)
  have hx : Twice (off S p q) (coord p q c) := g.rows
  have hy : Twice (off S p q) (coord q p c) := g.columns
  have h₁ := g.exactChart.balance g.size hm hi hx hy
  have h₂ := g.exactChart.opposite.balance g.size hm hi.neg hx.neg hy
  have h₃ := g.ordinary_count
  rw [g.hit_lines] at h₂ h₃
  have he := card_filter_add_card_filter_not
    (s := (ordinaryLines S).erase (line p q)) (OpenHit p q)
  have := card_erase_add_one g.edge
  omega

end LeafGrid

theorem ordinary_separation (hn : S.card = 2*m+2) (hm : 0 < m) (hh : highLines S = ∅)
    (hp : p ∈ leaves S) (hq : q ∈ leaves S) (hne : p ≠ q) (he : line p q ∈ ordinaryLines S) :
    m ≤ 2 * (((ordinaryLines S).erase (line p q)).filter (OpenHit p q)).card ∧
    m ≤ 2 * (((ordinaryLines S).erase (line p q)).filter (fun l => ¬ OpenHit p q l)).card := by
  obtain ⟨c,g⟩ := from_leaf_pair hp hq hne he hn hm
  exact LeafGrid.balance ⟨g,hh,he,hp,hq⟩ hm

end Orchard.Wiring

#print axioms Orchard.Wiring.sector_hit
#print axioms Orchard.Wiring.ordinary_separation
