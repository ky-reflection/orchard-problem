import Orchard.SmallGrid

/-!
# The doubled diagonals in odd size

With r the third point on the line at infinity, write r = (1−u)a + ub.
Rescaling the two axes by 1−u and u converts the r-direction to slope
one. At most two singletons are allowed, so at least m−1 of the m
possible pairs occur.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def diagonal (a b c : Point) (u : ℝ) (p : Point) : ℝ :=
  (1-u)*coord a b c p - u*coord b a c p

def pairs (T : Finset Point) (f : Point → ℝ) :=
  (T.image f).filter fun x => (T.filter fun p => f p = x).card = 2

variable {S : Finset Point} {a b c p q r : Point} {u : ℝ}

theorem ratio_of_third (hab : a ≠ b) (hr : r ∈ line a b) (hra : r ≠ a) (hrb : r ≠ b) :
    ∃ u : ℝ, u ≠ 0 ∧ 1-u ≠ 0 ∧
      r.1 - a.1 = u * (b.1 - a.1) ∧ r.2 - a.2 = u * (b.2 - a.2) := by
  suffices ∃ u : ℝ, r.1 - a.1 = u * (b.1 - a.1) ∧ r.2 - a.2 = u * (b.2 - a.2) by
    obtain ⟨u,hx,hy⟩ := this
    refine ⟨u, ?_, ?_, hx, hy⟩
    · intro he
      apply hra
      rw [he, zero_mul] at hx hy
      exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
    · intro he
      have he' : u = 1 := (sub_eq_zero.mp he).symm
      apply hrb
      rw [he', one_mul] at hx hy
      exact Prod.ext (by linarith) (by linarith)
  rw [mem_line, Collinear] at hr
  by_cases h : b.1 = a.1
  · have h' : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun e => hab (Prod.ext h.symm e.symm)
    rw [h, sub_self, zero_mul] at hr
    refine ⟨(r.2-a.2)/(b.2-a.2), ?_, (div_mul_cancel₀ _ h').symm⟩
    rw [h, sub_self, mul_zero]
    exact (mul_eq_zero.mp hr.symm).resolve_left h'
  · have h' := sub_ne_zero.mpr h
    refine ⟨(r.1-a.1)/(b.1-a.1), (div_mul_cancel₀ _ h').symm, ?_⟩
    apply mul_left_cancel₀ h'
    rw [hr, ← mul_assoc, mul_div_cancel₀ _ h', mul_comm]

theorem diagonal_eq_iff (hc : c ∉ line a b) (hp : p ∉ line a b) (hq : q ∉ line a b)
    (hx : r.1 - a.1 = u * (b.1 - a.1)) (hy : r.2 - a.2 = u * (b.2 - a.2)) :
    diagonal a b c u q = diagonal a b c u p ↔ q ∈ line r p := by
  have h₁ := coord_diff hp hq c
  have h₂ := coord_diff (outside_swap hp) (outside_swap hq) c
  rw [area_swap p b a, area_swap q b a, neg_mul_neg, area_cycle b c a,
    area_cycle c a b, area_swap a b c] at h₂
  have he : (1-u) * area p a q + u * area p b q = area p r q := by
    simp only [area, wedge, vec]
    linear_combination -(q.2 - p.2)*hx + (q.1 - p.1)*hy
  have h₀ : area a c b ≠ 0 := by
    rw [area_swap, neg_ne_zero, ← area_cycle]
    exact area_ne_iff.mpr hc
  have hd := mul_ne_zero (area_ne_iff.mpr hp) (area_ne_iff.mpr hq)
  have hi : (diagonal a b c u q - diagonal a b c u p) * (area p a b * area q a b) =
      area a c b * area p r q := by
    unfold diagonal
    rw [← he]
    linear_combination (1-u)*h₁ - u*h₂
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right hd, hi, mul_eq_zero_iff_left h₀,
    area_cycle p r q, area_swap r q p, neg_eq_zero, area_eq_zero]

/-- A diagonal fibre is exactly the remaining part of a line through r. -/
theorem diagonal_fibre (hr : r ∈ line a b) (hrb : r ≠ b) (hc : c ∉ line a b)
    (hp : p ∈ off S a b) (hx : r.1 - a.1 = u * (b.1 - a.1))
    (hy : r.2 - a.2 = u * (b.2 - a.2)) :
    ((off S a b).filter fun q => diagonal a b c u q = diagonal a b c u p) =
      (pointsOn S (line r p)).erase r := by
  have hab : a ≠ b := fun h => hc (by simp [h, Collinear])
  have hl := line_unique (l := line a b) ⟨a,b,hab,rfl⟩ hr (right_mem_line _ _) hrb
  have hoff : off S a b = off S r b := by unfold off; rw [hl]
  have hc' : c ∉ line r b := hl ▸ hc
  have hp' : p ∈ off S r b := hoff ▸ hp
  rw [← fibre_eq hc' hp']
  ext q
  rw [mem_filter, mem_filter]
  rw [← hoff]
  apply and_congr_right
  intro hq
  have hq' : q ∈ off S r b := hoff ▸ hq
  exact (diagonal_eq_iff hc (mem_off.mp hp).2 (mem_off.mp hq).2 hx hy).trans
    (coord_eq_iff hc' (mem_off.mp hp').2 (mem_off.mp hq').2).symm

theorem diagonal_count (hr : r ∈ pointsOn S (line a b)) (hrb : r ≠ b) (hc : c ∉ line a b)
    (hx : r.1 - a.1 = u * (b.1 - a.1)) (hy : r.2 - a.2 = u * (b.2 - a.2))
    (hl : line a b ∈ tripleLines S) :
    (pairs (off S a b) (diagonal a b c u)).card + 1 = (incidentLines S r 3).card := by
  obtain ⟨hrs,hr⟩ := mem_pointsOn.mp hr
  have hrm : line a b ∈ incidentLines S r 3 := mem_filter.mpr ⟨hl,hr⟩
  let T := off S a b
  let f := diagonal a b c u
  let L := (incidentLines S r 3).erase (line a b)
  have hrf : ∀ p ∈ T, r ≠ p := fun p hp e => (mem_off.mp hp).2 (e ▸ hr)
  have h₁ : ∀ p ∈ T, (T.filter fun q => f q = f p).card + 1 =
      (pointsOn S (line r p)).card := by
    intro p hp
    rw [show (T.filter fun q => f q = f p) = _ from diagonal_fibre hr hrb hc hp hx hy]
    exact card_erase_add_one (mem_pointsOn.mpr ⟨hrs,left_mem_line _ _⟩)
  have h₂ : ∀ l ∈ L, ∃ p ∈ T, l = line r p := by
    intro l h
    obtain ⟨hl',h⟩ := mem_erase.mp h
    obtain ⟨⟨hll,hcl⟩,hrl⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp h
    have hn : 0 < ((pointsOn S l).erase r).card := by
      rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hrs,hrl⟩), hcl]
      decide
    obtain ⟨p,hp⟩ := card_pos.mp hn
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hps,hpl⟩ := mem_pointsOn.mp hp
    have he := line_unique hll hrl hpl hne.symm
    refine ⟨p,mem_off.mpr ⟨hps, ?_⟩,he⟩
    intro hp'
    exact hl' (he.trans (line_unique (mem_tripleLines.mp hl).1 hr hp' hne.symm).symm)
  choose g hg he using h₂
  suffices L.card = (pairs T f).card by
    exact (congrArg (· + 1) this.symm).trans (card_erase_add_one hrm)
  apply card_bij (fun l h => f (g l h))
  · intro l h
    refine mem_filter.mpr ⟨mem_image_of_mem f (hg _ h), ?_⟩
    have hs := ((mem_incidentLines (by decide : 2 ≤ 3)).mp (mem_erase.mp h).2).1.2
    rw [he _ h, ← h₁ _ (hg _ h)] at hs
    exact Nat.add_right_cancel hs
  · intro l h k h' hfk
    have hk := (diagonal_eq_iff hc (mem_off.mp (hg _ h')).2 (mem_off.mp (hg _ h)).2 hx hy).mp hfk
    have he' := line_unique (l := line r (g k h')) ⟨_,_,hrf _ (hg _ h'),rfl⟩
      (left_mem_line _ _) hk (hrf _ (hg _ h))
    exact (he _ h).trans (he'.symm.trans (he _ h').symm)
  · intro x h
    obtain ⟨h,hc'⟩ := mem_filter.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have hℓ : line r p ∈ L := by
      refine mem_erase.mpr ⟨fun h => (mem_off.mp hp).2 (h ▸ right_mem_line r p),
        (mem_incidentLines (by decide : 2 ≤ 3)).mpr ⟨⟨⟨_,_,hrf _ hp,rfl⟩, ?_⟩, left_mem_line _ _⟩⟩
      rw [← h₁ _ hp, hc']
    refine ⟨line r p, hℓ, ?_⟩
    apply (diagonal_eq_iff hc (mem_off.mp hp).2 (mem_off.mp (hg _ hℓ)).2 hx hy).mpr
    exact Eq.mpr (congrArg (fun l => g (line r p) hℓ ∈ l) (he _ hℓ)) (right_mem_line _ _)

theorem diagonal_cap (hr : r ∈ pointsOn S (line a b)) (hrb : r ≠ b) (hc : c ∉ line a b)
    (hx : r.1 - a.1 = u * (b.1 - a.1)) (hy : r.2 - a.2 = u * (b.2 - a.2))
    (hh : highLines S = ∅) (p : Point) (hp : p ∈ off S a b) :
    ((off S a b).filter fun q => diagonal a b c u q = diagonal a b c u p).card ≤ 2 := by
  obtain ⟨hrs,hr⟩ := mem_pointsOn.mp hr
  have hrp : r ≠ p := fun h => (mem_off.mp hp).2 (h ▸ hr)
  rw [diagonal_fibre hr hrb hc hp hx hy, card_erase_of_mem (mem_pointsOn.mpr ⟨hrs,left_mem_line _ _⟩)]
  by_contra! h
  have h' : line r p ∈ highLines S := mem_highLines.mpr ⟨⟨_,_,hrp,rfl⟩,by omega⟩
  simp [hh] at h'

/-- Two points of each diagonal class account for a triple with the
third point on the line at infinity. The other classes are singletons. -/
def AlmostDoubled (T : Finset Point) (f : Point → ℝ) (m : ℕ) : Prop :=
  ((pairs T f).card = m ∨ (pairs T f).card + 1 = m) ∧
    ∀ p ∈ T, (T.filter fun q => f q = f p).card ≤ 2

theorem PairedGrid.diagonals {m : ℕ} (g : PairedGrid S a b c m)
    (hl : line a b ∈ tripleLines S)
    (hd : ∀ r ∈ pointsOn S (line a b), (incidentLines S r 2).card ≤ 2)
    (hh : highLines S = ∅) :
    ∃ u : ℝ, u ≠ 0 ∧ 1-u ≠ 0 ∧ AlmostDoubled (off S a b) (diagonal a b c u) m := by
  have h₀ := (mem_tripleLines.mp hl).2
  have hsub : ¬ pointsOn S (line a b) ⊆ {a,b} := by
    intro h
    have := card_le_card h
    have := card_insert_le a ({b} : Finset Point)
    rw [card_singleton] at this
    omega
  obtain ⟨r,hr,hne⟩ := not_subset.mp hsub
  rw [mem_insert, mem_singleton, not_or] at hne
  have hc := (mem_off.mp g.third).2
  have hab : a ≠ b := fun h => hc (by simp [h, Collinear])
  obtain ⟨u,hu,hv,hx,hy⟩ := ratio_of_third hab (mem_pointsOn.mp hr).2 hne.1 hne.2
  refine ⟨u,hu,hv,?_, diagonal_cap hr hne.2 hc hx hy hh⟩
  have hs := off_card S a b
  rw [h₀, g.size] at hs
  have hc' := diagonal_count hr hne.2 hc hx hy hl
  have hp := incident_partition_no_high (mem_pointsOn.mp hr).1 hh
  have hd' := hd _ hr
  omega

end Orchard.KM

namespace Orchard.Small
open KM

variable {S : Finset Point}

theorem diagonals_17 (hn : S.card = 17) (ht : 41 ≤ triples S) :
    ∃ a b c u, line a b ∈ tripleLines S ∧ PairedGrid S a b c 7 ∧
      u ≠ 0 ∧ 1-u ≠ 0 ∧ AlmostDoubled (off S a b) (diagonal a b c u) 7 := by
  obtain ⟨a,b,c,hl,g,hd⟩ := grid_17 hn ht
  obtain ⟨u,h⟩ := g.diagonals hl hd (candidates_17 hn ht).1
  exact ⟨a,b,c,u,hl,g,h⟩

theorem diagonals_19 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    ∃ a b c u, line a b ∈ tripleLines S ∧ PairedGrid S a b c 8 ∧
      u ≠ 0 ∧ 1-u ≠ 0 ∧ AlmostDoubled (off S a b) (diagonal a b c u) 8 := by
  obtain ⟨a,b,c,hl,g,hd⟩ := grid_19 hn ht
  obtain ⟨u,h⟩ := g.diagonals hl hd (candidates_19 hn ht).1
  exact ⟨a,b,c,u,hl,g,h⟩

end Orchard.Small

#print axioms Orchard.KM.diagonal_count
#print axioms Orchard.Small.diagonals_17
#print axioms Orchard.Small.diagonals_19
