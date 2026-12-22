import Orchard.KMChart
import Orchard.SmallPivots

/-!
# Paired coordinate charts for 17, 18, 19 and 20 points

The chart size and all fibres are deduced from the actual spanned lines.
In odd size a third original is on the line at infinity. In even size
the two points at infinity form an ordinary edge joining leaves.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

variable {S : Finset Point} {a b c p q : Point}

theorem fibre_eq (hc : c ∉ line a b) (hp : p ∈ off S a b) :
    ((off S a b).filter fun q => coord a b c q = coord a b c p) =
      (pointsOn S (line a p)).erase a := by
  have hp' := (mem_off.mp hp).2
  have hap : a ≠ p := fun he => hp' (he ▸ left_mem_line a b)
  have hab : a ≠ b := fun he => hc (by simp [he, Collinear])
  ext q
  rw [mem_filter, mem_erase, mem_pointsOn]
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨hqs, hq'⟩ := mem_off.mp hq
    exact ⟨fun h => hq' (h.symm ▸ left_mem_line a b), hqs,
      (coord_eq_iff hc hp' hq').mp he⟩
  · rintro ⟨hne, hqs, hq⟩
    have hq' : q ∉ line a b := by
      intro h
      have h₁ := line_unique (l := line a b) ⟨_,_,hab,rfl⟩ (left_mem_line _ _) h hne.symm
      have h₂ := line_unique (l := line a p) ⟨_,_,hap,rfl⟩ (left_mem_line _ _) hq hne.symm
      rw [h₁, ← h₂] at hp'
      exact hp' (right_mem_line _ _)
    exact ⟨mem_off.mpr ⟨hqs,hq'⟩, (coord_eq_iff hc hp' hq').mpr hq⟩

def Doubled (T : Finset Point) (f : Point → ℝ) : Prop :=
  ∀ p ∈ T, (T.filter fun q => f q = f p).card = 2

theorem Doubled.count {T : Finset Point} {f : Point → ℝ} (h : Doubled T f) :
    T.card = (T.image f).card * 2 := by
  rw [card_eq_sum_card_image f T]
  apply sum_const_nat
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact h p hp

theorem doubled_of_lines (ha : a ∈ S) (hc : c ∉ line a b)
    (hl : ∀ p ∈ off S a b, line a p ∈ tripleLines S) :
    Doubled (off S a b) (coord a b c) := by
  intro p hp
  rw [fibre_eq hc hp, card_erase_of_mem (mem_pointsOn.mpr ⟨ha,left_mem_line _ _⟩),
    (mem_tripleLines.mp (hl _ hp)).2]

theorem doubled_of_isolated (ha : a ∈ isolated S) (hc : c ∉ line a b) :
    Doubled (off S a b) (coord a b c) := by
  apply doubled_of_lines (mem_filter.mp ha).1 hc
  intro p hp
  obtain ⟨hp, hp'⟩ := mem_off.mp hp
  exact isolated_line ha hp (fun h => hp' (h ▸ left_mem_line a b))

theorem doubled_of_leaf (ha : a ∈ leaves S) (hb : b ∈ S) (hab : a ≠ b)
    (hl : line a b ∈ ordinaryLines S) (hc : c ∉ line a b) :
    Doubled (off S a b) (coord a b c) := by
  obtain ⟨ha, hd⟩ := mem_filter.mp ha
  apply doubled_of_lines ha hc
  intro p hp
  obtain ⟨hp, hp'⟩ := mem_off.mp hp
  have hap : p ≠ a := fun h => hp' (h.symm ▸ left_mem_line a b)
  have hbp : b ≠ p := fun h => hp' (h ▸ right_mem_line a b)
  by_contra h
  have hb' : b ∈ defectNeighbors S a := by
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨hab.symm, hb⟩, ?_⟩
    intro he
    have := (mem_ordinaryLines.mp hl).2
    have := (mem_tripleLines.mp he).2
    omega
  have hp'' : p ∈ defectNeighbors S a := mem_filter.mpr ⟨mem_erase.mpr ⟨hap, hp⟩, h⟩
  have hu : 1 < (defectNeighbors S a).card := one_lt_card.mpr ⟨b,hb',p,hp'',hbp⟩
  exact hu.ne hd.symm

/-- All points and both coordinate projections of a common paired chart. -/
structure PairedGrid (S : Finset Point) (a b c : Point) (m : ℕ) : Prop where
  first : a ∈ S
  second : b ∈ S
  third : c ∈ off S a b
  size : (off S a b).card = 2*m
  distinct : Set.InjOn (grid a b c) ↑(off S a b)
  collinear : ∀ p ∈ off S a b, ∀ q ∈ off S a b, ∀ r ∈ off S a b,
    Collinear (grid a b c p) (grid a b c q) (grid a b c r) ↔ Collinear p q r
  rows : Doubled (off S a b) (coord a b c)
  columns : Doubled (off S a b) (coord b a c)
  row_count : ((off S a b).image (coord a b c)).card = m
  column_count : ((off S a b).image (coord b a c)).card = m

theorem paired_grid {m : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ off S a b)
    (hs : (off S a b).card = 2*m)
    (h₁ : Doubled (off S a b) (coord a b c))
    (h₂ : Doubled (off S b a) (coord b a c)) : PairedGrid S a b c m := by
  rw [off_swap S b a] at h₂
  have hc' := (mem_off.mp hc).2
  refine ⟨ha, hb, hc, hs, grid_inj hc' S, ?_, h₁, h₂, ?_, ?_⟩
  · exact fun _ hp _ hq _ hr => grid_collinear_iff hc' (mem_off.mp hp).2
      (mem_off.mp hq).2 (mem_off.mp hr).2
  · have := h₁.count
    omega
  · have := h₂.count
    omega

theorem from_leaf_pair {m : ℕ} (ha : a ∈ leaves S) (hb : b ∈ leaves S)
    (hab : a ≠ b) (hl : line a b ∈ ordinaryLines S)
    (hn : S.card = 2*m+2) (hm : 0 < m) : ∃ c, PairedGrid S a b c m := by
  have hs := off_card S a b
  rw [(mem_ordinaryLines.mp hl).2, hn] at hs
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (off S a b).card by omega)
  have hswap := line_unique (mem_ordinaryLines.mp hl).1 (right_mem_line _ _) (left_mem_line _ _)
    hab.symm
  have hl' : line b a ∈ ordinaryLines S := hswap ▸ hl
  have hc' := (mem_off.mp hc).2
  exact ⟨c, paired_grid (mem_filter.mp ha).1 (mem_filter.mp hb).1 hc (by omega)
    (doubled_of_leaf ha (mem_filter.mp hb).1 hab hl hc')
    (doubled_of_leaf hb (mem_filter.mp ha).1 hab.symm hl' (outside_swap hc'))⟩

end Orchard.KM

namespace Orchard.Small
open KM

variable {S : Finset Point} {m : ℕ}

theorem Paired.grid (h : Paired S) (hn : S.card = 2*m+2) (hm : 0 < m) :
    ∃ a b c, line a b ∈ ordinaryLines S ∧ PairedGrid S a b c m := by
  obtain ⟨a, ha, b, hb, hab, hl⟩ := h.pair
  obtain ⟨c, hc⟩ := from_leaf_pair ha hb hab hl hn hm
  exact ⟨a,b,c,hl,hc⟩

theorem OddAxes.grid (h : OddAxes S) (hn : S.card = 2*m+3) (hm : 0 < m) :
    ∃ a b c, line a b ∈ tripleLines S ∧ PairedGrid S a b c m ∧
      ∀ r ∈ pointsOn S (line a b), (incidentLines S r 2).card ≤ 2 := by
  obtain ⟨a, ha, b, hb, _, hl, hr⟩ := h
  have hs := off_card S a b
  rw [(mem_tripleLines.mp hl).2, hn] at hs
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (off S a b).card by omega)
  have hc' := (mem_off.mp hc).2
  exact ⟨a, b, c, hl, paired_grid (mem_filter.mp ha).1 (mem_filter.mp hb).1 hc (by omega)
    (doubled_of_isolated ha hc') (doubled_of_isolated hb (outside_swap hc')), hr⟩

theorem grid_17 (hn : S.card = 17) (ht : 41 ≤ triples S) :
    ∃ a b c, line a b ∈ tripleLines S ∧ PairedGrid S a b c 7 ∧
      ∀ r ∈ pointsOn S (line a b), (incidentLines S r 2).card ≤ 2 :=
  (axes_17 hn ht).grid hn (by decide)

theorem grid_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    ∃ a b c, line a b ∈ ordinaryLines S ∧ PairedGrid S a b c 8 :=
  (paired_18 hn ht).1.grid hn (by decide)

theorem grid_19 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    ∃ a b c, line a b ∈ tripleLines S ∧ PairedGrid S a b c 8 ∧
      ∀ r ∈ pointsOn S (line a b), (incidentLines S r 2).card ≤ 2 :=
  (axes_19 hn ht).grid hn (by decide)

theorem grid_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    ∃ a b c, line a b ∈ ordinaryLines S ∧ PairedGrid S a b c 9 :=
  (paired_20 hn ht).1.grid hn (by decide)

end Orchard.Small

#print axioms Orchard.KM.fibre_eq
#print axioms Orchard.Small.grid_17
#print axioms Orchard.Small.grid_18
#print axioms Orchard.Small.grid_19
#print axioms Orchard.Small.grid_20
