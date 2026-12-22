import Orchard.CrossTerms
import Orchard.DefectHoles
import Orchard.FollowingRuns

/-!
# A single account over all runs of each pivot

Run overlaps never reduce an upper estimate for a sum of
nonnegative charges. This also handles repeated runs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form)
open Orchard.Dual (Spans)
open OrchardTail (Pivot)

variable {S : Finset Point} {d : Run} {p : Point} {a : Quote}

private theorem union_sum_le (A B : Finset Point) (f : Point → ℕ) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

theorem run_sum_bound (L : List Run) (f : Point → ℕ) (C : ℕ)
    (h : ∀ d ∈ L, (∑ x ∈ d.partners, f x) ≤ C) :
    (∑ x ∈ System.union (L.map Run.partners), f x) ≤ L.length*C := by
  induction L with
  | nil => simp [System.union]
  | cons d L ih =>
    have hd := h d List.mem_cons_self
    have hu := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hh := union_sum_le d.partners (System.union (L.map Run.partners)) f
    rw [List.map_cons,System.union,List.length_cons,add_mul,one_mul]
    omega

namespace ArrangementRuns

variable (c : ArrangementRuns S)

theorem entry_bound (hs : Spans S) (hn : 2 ≤ S.card) (hw : c.Witnessed)
    (ha : a.Checks) (hl : maxLine S ≤ a.sides)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a.population)
    (hp : p ∈ S) (hd : d ∈ c.runs p) :
    (∑ x ∈ d.partners, c.entry a p x) ≤ a.allowance := by
  have h := c.valid p hp d hd
  obtain ⟨ho,ht⟩ := hw p hp d hd
  by_cases he : p ∈ highPoints S
  · exact c.entry_high a he ha h ht hd
  have h₀ := c.entry_clean a he ha h
  have h₁ := c.own_score a h ht hd
  by_cases hm : d.m ≤ a.sides
  · have := c.reverse_bound a h
    have := ha.2.2.2.1 d.m h.five hm
    omega
  obtain ⟨F,hf,hline⟩ : ∃ F, Supports p d.partners F ∧ F.noLine := by
    have hh := h.path
    have := h.card
    rcases hh.classify with ⟨F,hF,hL⟩|hL|⟨_,_,_,hhigh,_⟩|⟨_,_,_,l,hil,_,_,hit⟩
    · exact ⟨F,hF,hL⟩
    · have := hL.card_le hn (hh.subset.trans (erase_subset _ _))
      omega
    · exact (he hhigh).elim
    · have := hh.pair_bound (Subset.refl d.partners) l hit
      have := line_le_max hn hil
      omega
  have hf' := hb F hf.1 hline
  have hx := (h.four_smooth_rows ho hf hline).trans hf'
  rw [h.card] at hx
  have := c.reverse_score a h ht hs hf hline hf'
  have := ha.2.2.2.2 d.m h.five hx
  omega

theorem account_with (ha : 8*(a.price+a.cap) ≤ a.allowance) (hp : p ∈ S) (e : ℕ)
    (hu : (∑ x ∈ System.union ((c.runs p).map Run.partners), c.entry a p x) ≤
      (c.runs p).length*a.allowance + e) :
    8 * (∑ x ∈ S.erase p, (c.entry a p x : ℤ)) +
      ((a.allowance:ℤ) - 8*((a.price:ℤ)+a.cap)) * (defectDegree S p : ℤ) ≤
      (a.allowance:ℤ) * (c.system.pivot p).charge + 8*e := by
  have hh : (∑ x ∈ c.system.holes p, c.entry a p x) ≤
      (c.system.holes p).card * (a.price+a.cap) := by
    have := sum_le_sum (s := c.system.holes p) fun x _ => c.entry_le a p x
    rwa [sum_const,smul_eq_mul] at this
  have hs : S.erase p ⊆ c.system.holes p ∪ System.union ((c.runs p).map Run.partners) := by
    intro x hx
    by_cases hm : x ∈ c.system.covered p
    · exact mem_union_right _ hm
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
  have hx := sum_le_sum_of_subset (f := c.entry a p) hs
  have hy := union_sum_le (c.system.holes p) (System.union ((c.runs p).map Run.partners))
    (c.entry a p)
  have hl : (∑ x ∈ S.erase p, c.entry a p x) ≤
      (c.runs p).length*a.allowance + (c.system.holes p).card*(a.price+a.cap) + e := by omega
  have hi := Int.ofNat_le.mpr hl
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul] at hi
  have hd := c.degree_le_holes hp
  rw [System.holes_card] at hd
  have hd' := Int.mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (a.allowance:ℤ)-8*((a.price:ℤ)+a.cap) by omega)
  rw [Pivot.charge,System.holes_card,System.count]
  simp only [system,List.length_map] at *
  linarith only [hi,hd']

theorem account_at (ha : a.Checks) (hp : p ∈ S)
    (hb : ∀ d ∈ c.runs p, (∑ x ∈ d.partners, c.entry a p x) ≤ a.allowance) :
    8 * (∑ x ∈ S.erase p, (c.entry a p x : ℤ)) +
      ((a.allowance:ℤ) - 8*((a.price:ℤ)+a.cap)) * (defectDegree S p : ℤ) ≤
      (a.allowance:ℤ) * (c.system.pivot p).charge := by
  simpa using c.account_with (a := a) ha.2.1 hp 0 (by
    simpa using run_sum_bound (c.runs p) _ _ hb)

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.run_sum_bound
#print axioms Orchard.RealRows.ArrangementRuns.entry_bound
#print axioms Orchard.RealRows.ArrangementRuns.account_with
#print axioms Orchard.RealRows.ArrangementRuns.account_at
