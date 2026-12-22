import Orchard.ArrangementRuns

/-!
# The first three rows lie outside the partners of a run

Every column occurs in a three-column hexagon. Its nine distinct
entries separate the two first rows and the pivot from both partners
of the column. Any supporting cubic without a line component contains
all three rows even if its equation was chosen independently.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {S T : Finset Point} {p q r : Point} {F G : Form ℝ}

theorem Regular.smooth_first (hr : Regular S p q r) (hl : F.noLine)
    (hp : ZeroAt F p) (hq : ZeroAt F q) (hr' : ZeroAt F r) :
    p ∈ smoothSet S F := by
  have hs : pointsOn S (line p q) ⊆ pointsOn (zeroSet S F) (line p q) := by
    intro t ht
    obtain ⟨ht,hm⟩ := mem_pointsOn.mp ht
    refine mem_pointsOn.mpr ⟨mem_zeroSet.mpr ⟨ht,?_⟩,hm⟩
    rcases (hr.mem_iff ht).mp hm with rfl|rfl|rfl
    exacts [hp,hq,hr']
  have he := three_smooth hl hr.isLine (hr.card.ge.trans (card_le_card hs))
  have hm := hs (mem_pointsOn.mpr ⟨hr.p_mem,left_mem_line _ _⟩)
  rw [← he] at hm
  exact (mem_pointsOn.mp hm).1

theorem Supports.transfer (hf : Supports p T F) (hl : F.noLine)
    (ht : T ⊆ S) (hn : 10 ≤ T.card) (hg : Supports p T G) (hq : ZeroAt G q) : ZeroAt F q := by
  have hs : Supports q T G := ⟨hg.1,hq,hg.2.2⟩
  have hu : T ⊆ zeroSet S F := fun t h => mem_zeroSet.mpr ⟨ht h,hf.2.2 t h⟩
  by_contra h
  have := hs.nine (S := S) hf.1 hl h
  rw [inter_eq_right.mpr hu] at this
  omega

namespace Run

def rows (d : Run) (p : Point) : Finset Point := {p,d.u,d.v}

namespace Valid

variable {d : Run} (h : d.Valid S p)
include h

theorem rows_card : (d.rows p).card = 3 := by
  have hn := h.five
  have hm := (h.middle 0 (by omega)).nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hm
  have hp : p ≠ d.u := by tauto
  have hq : d.v ≠ p := by tauto
  have hu : d.v ≠ d.u := by tauto
  simp [rows,hp,hq.symm,hu.symm]

theorem row_separation {i : ℕ} (hi : i < d.m) :
    d.q i ∉ d.rows p ∧ d.r i ∉ d.rows p := by
  have hn := h.five
  obtain ⟨j,hj,hij⟩ : ∃ j, j+2 < d.m ∧ (i = j ∨ i = j+1 ∨ i = j+2) := by
    by_cases hh : i+2 < d.m
    · exact ⟨i,hh,Or.inl rfl⟩
    exact ⟨d.m-3,by omega,by omega⟩
  have hm := (h.middle j hj).nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hm
  simp only [rows,mem_insert,mem_singleton]
  grind

theorem row_disjoint : Disjoint d.partners (d.rows p) := by
  apply disjoint_left.mpr
  intro t ht
  rcases partners_cases ht with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  exacts [(h.row_separation hi).1,(h.row_separation hi).2]

theorem row_equation : ∃ G : Form ℝ, Supports p d.partners G ∧ ZeroAt G d.u ∧ ZeroAt G d.v := by
  have hn := h.five
  rcases h.outer 0 (by omega) with ⟨w,hw⟩ | ⟨w,hw⟩
  · obtain ⟨G,hg,hu,hv,_⟩ := h.single_equation hw
    exact ⟨G,hg,hu,hv⟩
  · obtain ⟨G,hg,hu,hv,_⟩ := h.flip.single_equation hw
    rw [partners_flip] at hg
    exact ⟨G,hg,hv,hu⟩

theorem row_smooth (hf : Supports p d.partners F) (hl : F.noLine) :
    d.partners ∪ d.rows p ⊆ smoothSet S F := by
  have hn := h.five
  have hh := h.central 0 (by omega)
  have hm (i : ℕ) (hi : i < d.m) := hf.2.2 _ (q_mem hi)
  have hr (i : ℕ) (hi : i < d.m) := hf.2.2 _ (r_mem hi)
  obtain ⟨G,hg,hu,hv⟩ := h.row_equation
  have ht := h.path.subset.trans (erase_subset _ _)
  have hu' := hf.transfer hl ht h.path.size hg hu
  have hv' := hf.transfer hl ht h.path.size hg hv
  intro t ht
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨r,hr',hreg⟩ := h.pairs t ht
    exact hreg.swap.smooth_first hl (hf.2.2 _ ht) hf.2.1 (hf.2.2 _ hr')
  · simp only [rows,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact hh.smooth_first hl hf.2.1 (hm 0 (by omega)) (hr 0 (by omega))
    · exact (h.plus 0 (by omega)).smooth_first hl hu' (hm 1 (by omega)) (hr 0 (by omega))
    · exact (h.minus 0 (by omega)).smooth_first hl hv' (hr 1 (by omega)) (hm 0 (by omega))

theorem three_smooth_rows (hf : Supports p d.partners F) (hl : F.noLine) :
    d.partners.card + 3 ≤ (smoothSet S F).card := by
  have hs := card_le_card (h.row_smooth hf hl)
  rwa [card_union_of_disjoint h.row_disjoint,h.rows_card] at hs

end Valid
end Run

namespace ArrangementRuns

variable (c : ArrangementRuns S)

theorem support_three_smooth (hp : p ∈ S) (ht : T ∈ c.system.strips p)
    (hf : Supports p T F) (hl : F.noLine) : T.card + 3 ≤ (smoothSet S F).card := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  exact (c.valid p hp d hd).three_smooth_rows hf hl

theorem support_three (hp : p ∈ S) (ht : T ∈ c.system.strips p)
    (hf : Supports p T F) (hl : F.noLine) : T.card + 3 ≤ (zeroSet S F).card := by
  have := c.support_three_smooth hp ht hf hl
  have := smooth_add_singular S F
  omega

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.Run.Valid.row_disjoint
#print axioms Orchard.RealRows.Run.Valid.row_equation
#print axioms Orchard.RealRows.Run.Valid.row_smooth
#print axioms Orchard.RealRows.ArrangementRuns.support_three_smooth
#print axioms Orchard.RealRows.ArrangementRuns.support_three
