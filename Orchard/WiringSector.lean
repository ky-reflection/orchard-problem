import Orchard.WiringRank
import Orchard.KMGraphBound

/-!
# Sector crossings and rank mismatches

A finite chart may omit points on its line at infinity. A secant of
finite points with two different coordinates must contain all of its
original points in the chart. We count the inversion neighbours in
fibres of the map taking a pair to its spanned line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

structure Chart (S T : Finset Point) (X Y : Point → ℝ) : Prop where
  subset : T ⊆ S
  small : highLines S = ∅
  distinct : ∀ a ∈ T, ∀ b ∈ T, X a = X b → Y a = Y b → a = b
  collinear : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, c ∈ line a b →
    (X b - X a)*(Y c - Y a) = (Y b - Y a)*(X c - X a)
  whole : ∀ a ∈ T, ∀ b ∈ T, X a ≠ X b → Y a ≠ Y b → pointsOn S (line a b) ⊆ T

def crossings (S T : Finset Point) (X Y : Point → ℝ) (m : ℕ) :=
  (linesOfSize S m).filter fun l => ∃ a ∈ T, ∃ b ∈ T, Inv X Y a b ∧ line a b = l

def events (S T : Finset Point) (X Y : Point → ℝ) (a : Point) (m : ℕ) :=
  (crossings S T X Y m).filter fun l => a ∈ l

variable {S T : Finset Point} {X Y : Point → ℝ} {a b c d : Point} {l : Set Point} {m : ℕ}

namespace Chart
variable (h : Chart S T X Y)
include h

theorem flip : Chart S T (-X) Y := by
  refine ⟨h.subset,h.small,?_,?_,?_⟩
  · intro a ha b hb hx hy
    exact h.distinct a ha b hb (neg_injective hx) hy
  · intro a ha b hb c hc he
    simp only [Pi.neg_apply]
    linear_combination -h.collinear _ ha _ hb _ hc he
  intro a ha b hb hx hy
  exact h.whole _ ha _ hb (fun e => hx (congrArg Neg.neg e)) hy

theorem same_inv (ha : a ∈ T) (hb : b ∈ T) (he : Inv X Y a b)
    (hc : c ∈ pointsOn S (line a b)) (hac : a ≠ c) : Inv X Y a c := by
  have hc₀ := h.whole _ ha _ hb he.xne he.yne hc
  have hm := h.collinear _ ha _ hb _ hc₀ (mem_pointsOn.mp hc).2
  have hne : X c - X a ≠ 0 := by
    intro e
    rw [e,mul_zero] at hm
    have he' := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr he.xne.symm)
    exact hac (h.distinct _ ha _ hc₀ (sub_eq_zero.mp e).symm (sub_eq_zero.mp he').symm)
  exact KM.negative_transfer he hne hm

theorem all_inv (ha : a ∈ T) (hb : b ∈ T) (he : Inv X Y a b)
    (hc : c ∈ pointsOn S (line a b)) (hd : d ∈ pointsOn S (line a b))
    (hcd : c ≠ d) : Inv X Y c d := by
  by_cases hac : a = c
  · subst c
    exact h.same_inv ha hb he hd hcd
  have he₁ := h.same_inv ha hb he hc hac
  have hc₀ := h.whole _ ha _ hb he.xne he.yne hc
  have hl := line_unique (l := line a b) ⟨_,_,he.ne,rfl⟩ (mem_pointsOn.mp hc).2
    (left_mem_line _ _) (Ne.symm hac)
  exact h.same_inv hc₀ ha he₁.symm (hl ▸ hd) hcd

theorem covered (hl : l ∈ crossings S T X Y m) : pointsOn S l ⊆ T := by
  obtain ⟨_,a,ha,b,hb,he,rfl⟩ := mem_filter.mp hl
  exact h.whole _ ha _ hb he.xne he.yne

theorem fibre (ha : a ∈ T) (hm : 2 ≤ m) (hl : l ∈ events S T X Y a m) :
    ((inversions T X Y a).filter fun b => line a b = l).card = m-1 := by
  obtain ⟨hl,ha'⟩ := mem_filter.mp hl
  obtain ⟨hi,hc⟩ := (mem_linesOfSize hm).mp (mem_filter.mp hl).1
  have hsub := h.covered hl
  have hp : a ∈ pointsOn S l := mem_pointsOn.mpr ⟨h.subset ha,ha'⟩
  have he : ((inversions T X Y a).filter fun b => line a b = l) = (pointsOn S l).erase a := by
    ext b
    rw [mem_filter,inversions,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hb,he⟩,rfl⟩
      exact ⟨he.ne.symm,mem_pointsOn.mpr ⟨h.subset hb,right_mem_line _ _⟩⟩
    rintro ⟨hne,hb⟩
    refine ⟨⟨hsub hb,?_⟩,(line_unique hi ha' (mem_pointsOn.mp hb).2 hne.symm).symm⟩
    obtain ⟨_,c,hct,d,hdt,he,rfl⟩ := mem_filter.mp hl
    exact h.all_inv hct hdt he hp hb hne.symm
  rw [he,card_erase_of_mem hp,hc]

theorem inv_count (ha : a ∈ T) :
    (inversions T X Y a).card = (events S T X Y a 2).card + 2*(events S T X Y a 3).card := by
  have hm : Set.MapsTo (line a) ↑(inversions T X Y a)
      ↑(events S T X Y a 2 ∪ events S T X Y a 3) := by
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    have hl : line a b ∈ lines S :=
      mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨h.subset ha,h.subset hb,he.ne⟩,rfl⟩
    have hc := (mem_lines.mp hl).2
    have h₄ : (pointsOn S (line a b)).card < 4 := by
      by_contra! hgt
      have hh : line a b ∈ highLines S := mem_filter.mpr ⟨hl,hgt⟩
      simp [h.small] at hh
    have hm {m : ℕ} (e : (pointsOn S (line a b)).card = m) : line a b ∈ events S T X Y a m :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl,e⟩,a,ha,b,hb,he,rfl⟩,left_mem_line _ _⟩
    exact mem_union.mpr ((show (pointsOn S (line a b)).card = 2 ∨
      (pointsOn S (line a b)).card = 3 by omega).imp (fun e => hm e) (fun e => hm e))
  have hd : Disjoint (events S T X Y a 2) (events S T X Y a 3) := by
    apply disjoint_left.mpr
    intro l hl hk
    have h₂ := (mem_ordinaryLines.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
    have h₃ := (mem_tripleLines.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
    omega
  rw [card_eq_sum_card_fiberwise hm,sum_union hd,
    sum_const_nat (fun _ hl => h.fibre ha (by decide : 2 ≤ 2) hl),
    sum_const_nat (fun _ hl => h.fibre ha (by decide : 2 ≤ 3) hl)]
  omega

theorem rank_parity (ha : a ∈ T) :
    a ∈ needs T X Y ↔ (events S T X Y a 2).card % 2 = 1 := by
  rw [mem_needs ha,h.inv_count ha]
  omega

theorem sum_events {m : ℕ} (hm : 2 ≤ m) :
    ∑ a ∈ T, (events S T X Y a m).card = (crossings S T X Y m).card * m := by
  have he (l : Set Point) (hl : l ∈ crossings S T X Y m) :
      (T.filter (· ∈ l)).card = m := by
    have h₀ : T.filter (· ∈ l) = pointsOn S l := by
      apply Finset.Subset.antisymm
      · intro a ha
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        exact mem_pointsOn.mpr ⟨h.subset ha,he⟩
      exact fun a ha => mem_filter.mpr ⟨h.covered hl ha,(mem_pointsOn.mp ha).2⟩
    rw [h₀]
    exact ((mem_linesOfSize hm).mp (mem_filter.mp hl).1).2
  rw [← sum_const_nat he]
  simp only [events,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

end Chart

/-- Each two ordinary incidences on a wire beyond its mismatch cost one unit. -/
def extra (S T : Finset Point) (X Y : Point → ℝ) :=
  ∑ a ∈ T, (events S T X Y a 2).card / 2

def inversionCount (T : Finset Point) (X Y : Point → ℝ) :=
  (∑ a ∈ T, (inversions T X Y a).card) / 2

namespace Chart
variable (h : Chart S T X Y)
include h

theorem ordinary_split :
    2 * (crossings S T X Y 2).card = (needs T X Y).card + 2 * extra S T X Y := by
  rw [mul_comm,← h.sum_events (by decide : 2 ≤ 2)]
  rw [extra, needs, card_eq_sum_ones (T.filter _), sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have he := h.rank_parity ha
  rw [needs,mem_filter,and_iff_right ha] at he
  simp only [he]
  split <;> omega

theorem inversion_total :
    inversionCount T X Y = (crossings S T X Y 2).card + 3*(crossings S T X Y 3).card := by
  have he : ∑ a ∈ T, (inversions T X Y a).card =
      ∑ a ∈ T, ((events S T X Y a 2).card + 2*(events S T X Y a 3).card) :=
    sum_congr rfl fun _ ha => h.inv_count ha
  rw [inversionCount, he, sum_add_distrib, ← mul_sum,
    h.sum_events (by decide : 2 ≤ 2), h.sum_events (by decide : 2 ≤ 3)]
  omega

theorem sector_count :
    (needs T X Y).card % 2 = 0 ∧
    inversionCount T X Y = (needs T X Y).card / 2 + extra S T X Y +
      3 * (crossings S T X Y 3).card := by
  have := h.ordinary_split
  have := h.inversion_total
  omega

end Chart
end Orchard.Wiring

#print axioms Orchard.Wiring.Chart.inv_count
#print axioms Orchard.Wiring.Chart.rank_parity
#print axioms Orchard.Wiring.Chart.sum_events
#print axioms Orchard.Wiring.Chart.sector_count
