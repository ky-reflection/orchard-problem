import Orchard.StripRows

/-!
# A common second row on one side

The non-switching sweep supplies one fixed second row for the
whole strip. Its point is different from every partner, including
the two unused entries at each end, and from the first three rows.
It is a fourth extra smooth point on every line-free support.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Run
open OrchardPlane (Form)

def OneSided (d : Run) (S : Finset Point) : Prop :=
  ∃ w, ∀ i, i + 2 < d.m → Regular S w (d.q (i+2)) (d.r i)

namespace Valid

variable {d : Run} {S : Finset Point} {p w : Point} {F : Form ℝ} (h : d.Valid S p)
include h

theorem outer_separate (hw : ∀ i, i+2 < d.m → Regular S w (d.q (i+2)) (d.r i)) :
    w ∉ d.partners ∪ d.rows p := by
  have hm := h.five
  have hi := hw 0 (by omega)
  have hj : Regular S w (d.q (d.m-1)) (d.r (d.m-3)) := by
    have := hw (d.m-3) (by omega)
    rwa [show d.m-3+2 = d.m-1 by omega] at this
  have hu : d.u ∈ d.rows p := by simp [rows]
  intro hw'
  rcases mem_union.mp hw' with hpart|hrow
  · rcases partners_cases hpart with ⟨i,hit,rfl⟩|⟨i,hit,rfl⟩
    · by_cases he : 2 ≤ i
      · have := (hw (i-2) (by omega)).pq
        rw [Nat.sub_add_cancel he] at this
        exact this rfl
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · have he := hi.swap_last.unique (h.central 0 (by omega)).swap.swap_last
        exact (h.central 2 (by omega)).pq he.symm
      · have he := hi.swap_last.unique (h.plus 0 (by omega)).swap.swap_last
        exact (h.row_separation (i := 2) (by omega)).1 (he.symm ▸ hu)
    · by_cases he : i+2 < d.m
      · exact (hw i he).pr rfl
      rcases (show i=d.m-2 ∨ i=d.m-1 by omega) with he|he
      · subst i
        have hr := h.plus (d.m-2) (by omega)
        rw [show d.m-2+1 = d.m-1 by omega] at hr
        have he := hj.swap.unique hr.swap.swap_last
        exact (h.row_separation (i := d.m-3) (by omega)).2 (he.symm ▸ hu)
      subst i
      have he := hj.swap.unique (h.central (d.m-1) (by omega)).swap.swap_last
      exact (h.central (d.m-3) (by omega)).pr he.symm
  simp only [rows,mem_insert,mem_singleton] at hrow
  rcases hrow with rfl|rfl|rfl
  · exact h.r_ne (by omega) (by omega) (by omega) (hi.unique (h.central 2 (by omega)))
  · exact h.r_ne (by omega) (by omega) (by omega) (hi.unique (h.plus 1 (by omega)))
  · exact h.r_ne (by omega) (by omega) (by omega) (hi.unique (h.minus 2 (by omega)).swap_last)

theorem four_smooth_rows (hs : d.OneSided S) (hf : Supports p d.partners F) (hl : F.noLine) :
    d.partners.card + 4 ≤ (smoothSet S F).card := by
  obtain ⟨w,hw⟩ := hs
  have hm := h.five
  have ho : OuterAt S d.q d.r 0 w :=
    ⟨hw 0 (by omega),hw 1 (by omega),hw 2 (by omega)⟩
  obtain ⟨G,hg,_,_,hGw⟩ := h.single_equation ho
  have hFw := hf.transfer hl (h.path.subset.trans (erase_subset _ _)) h.path.size hg hGw
  have hw' := ho.1.smooth_first hl hFw (hf.2.2 _ (q_mem (by omega)))
    (hf.2.2 _ (r_mem (by omega)))
  have hc := card_le_card (insert_subset hw' (h.row_smooth hf hl))
  rw [card_insert_of_notMem (h.outer_separate hw),card_union_of_disjoint h.row_disjoint,
    h.rows_card] at hc
  exact hc

end Valid
end Orchard.RealRows.Run

#print axioms Orchard.RealRows.Run.Valid.outer_separate
#print axioms Orchard.RealRows.Run.Valid.four_smooth_rows
