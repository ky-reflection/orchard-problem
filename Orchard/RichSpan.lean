import Orchard.WholePrice
import Orchard.StripRows

/-!
# Exact strip sizes and the line component alternative

The price of the cheapest pivot and the parity of the number of
partners give a bound on the largest required strip. The number
of pairs on a line of size at least five is already included in X.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {T : Finset Point} {p : Point} {F : Form ℝ}

theorem rich_line_cost (S : Finset Point) (h : 5 ≤ maxLine S) :
    (maxLine S : ℤ) * ((maxLine S : ℤ) - 1) ≤ 2 * (richCost S : ℤ) := by
  have hs : (lines S).Nonempty := by
    by_contra he
    rw [maxLine,not_nonempty_iff_eq_empty.mp he,sup_empty] at h
    exact (show ¬ (5 ≤ (0 : ℕ)) by decide) h
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup (lines S) hs (fun k => (pointsOn S k).card)
  change maxLine S = (pointsOn S l).card at he
  rw [he] at h ⊢
  have hu : (pointsOn S l).card.choose 2 ≤ richCost S :=
    single_le_sum (f := fun k => (pointsOn S k).card.choose 2) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hl,h⟩)
  have hm := twice_choose_two (pointsOn S l).card
  have hv : (1 : ℕ) ≤ (pointsOn S l).card := by omega
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub hv,← Nat.cast_mul]
  omega

theorem clean_support (c : ArrangementRuns S) (hn : 2 ≤ S.card) (hp : p ∈ S)
    (hh : p ∉ highPoints S) (ht : T ∈ c.system.strips p)
    (hl : 2 * maxLine S < T.card) :
    ∃ F : Form ℝ, F.full ∧ F.noLine ∧ T.card + 3 ≤ (zeroSet S F).card := by
  have h := c.paths p hp T ht
  rcases h.classify with ⟨F,hF,hf⟩ | hlines | ⟨_,_,_,he,_⟩ | ⟨_,_,_,l,hil,_,_,hit⟩
  · exact ⟨F,hF.1,hf,c.support_three hp ht hF hf⟩
  · have := hlines.card_le hn (h.subset.trans (erase_subset _ _))
    omega
  · exact (hh he).elim
  · have := h.pair_bound (Finset.Subset.refl T) l hit
    have := line_le_max hn hil
    omega

theorem even_size (c : ArrangementRuns S) (hp : p ∈ S)
    (ht : T ∈ c.system.strips p) : ∃ k, T.card = 2*k := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  exact ⟨d.m,(c.valid p hp d hd).card⟩

theorem clean_span (c : ArrangementRuns S) (hn : 2 ≤ S.card) (hp : p ∈ S)
    (hh : p ∉ highPoints S) {s : ℤ} (hl : 2 * (maxLine S : ℤ) ≤ s)
    (h : ∀ F : Form ℝ, F.full → F.noLine → ∀ k : ℕ,
      2*k + 3 ≤ (zeroSet S F).card → (2 : ℤ)*k ≤ s) :
    (S.card : ℤ) - 1 ≤ (c.system.pivot p).count*s + (c.system.pivot p).holes := by
  have ht : ∀ i ∈ (c.system.pivot p).sizes, (i : ℤ) ≤ s := by
    intro i hi
    obtain ⟨T,hT,rfl⟩ := c.system.mem_sizes.mp hi
    by_cases he : 2 * maxLine S < T.card
    · obtain ⟨F,hf,hg,hc⟩ := clean_support c hn hp hh hT he
      obtain ⟨k,hk⟩ := even_size c hp hT
      have := h F hf hg k (by omega)
      omega
    omega
  have := (c.system.pivot p).span_le ht
  have hu := c.system.covers hp
  unfold Pivot.Covers at hu
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.rich_line_cost
#print axioms Orchard.RealRows.clean_support
#print axioms Orchard.RealRows.even_size
#print axioms Orchard.RealRows.clean_span
