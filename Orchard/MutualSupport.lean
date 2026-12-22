import Orchard.MutualSum

/-!
# A common label chosen from a crossing

It suffices to know a line-free support on one side of a
crossing. It need not be the deeper side. A clean pivot with
more columns than the maximum collinearity supplies such a
support by the classification of strip paths.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {p q : Point} {d e : Run} {L : Finset (Point × Run)}

def Crossed (S : Finset Point) (p q : Point) (d e : Run) : Prop :=
  ∃ b c : Bool, ∃ i j,
    Interior S p q (if b then d.flip else d) i ∧
    Interior S q p (if c then e.flip else e) j ∧
    ((0 < i ∧ i+3 < d.m) ∨ (0 < j ∧ j+3 < e.m))

def Run.Free (d : Run) (p : Point) := ∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine

def Run.Long (d : Run) (S : Finset Point) (p : Point) : Prop :=
  p ∉ highPoints S ∧ maxLine S < d.m

theorem Run.Valid.free (h : d.Valid S p) (hn : 2 ≤ S.card) (hh : d.Long S p) : d.Free p := by
  have hc := h.card
  have hu := hh.2
  have hp := h.path
  rcases hp.classify with ⟨F,hF,hL⟩|hL|⟨_,_,_,hhigh,_⟩|⟨_,_,_,l,hil,_,_,hit⟩
  · exact ⟨F,hF,hL⟩
  · have := hL.card_le hn (hp.subset.trans (erase_subset _ _))
    omega
  · exact (hh.1 hhigh).elim
  have := hp.pair_bound (Subset.refl d.partners) l hit
  have := line_le_max hn hil
  omega

theorem Run.region_flip (d : Run) (p : Point) : d.flip.region p = d.region p := by
  rw [Run.region,Run.partners_flip]
  simp only [Run.region,Run.rows,Run.flip,pair_comm d.v d.u]

theorem Run.Inside.valid (h : d.Inside S p q) : d.Valid S p := by
  obtain ⟨b,_,hi⟩ := h
  cases b
  · exact hi.valid
  exact hi.valid.flip

namespace Crossed

theorem of_deep (hd : d.Deep S p q) (he : e.Inside S q p) : Crossed S p q d e := by
  obtain ⟨b,i,hi,hi'⟩ := hd
  obtain ⟨c,j,hj⟩ := he
  exact ⟨b,c,i,j,hi,hj,.inl hi'⟩

variable (h : Crossed S p q d e)
include h

theorem swap : Crossed S q p e d := by
  obtain ⟨b,c,i,j,hi,hj,hh⟩ := h
  exact ⟨c,b,j,i,hj,hi,hh.symm⟩

theorem inside : d.Inside S p q := by
  obtain ⟨b,_,i,_,hi,_⟩ := h
  exact ⟨b,i,hi⟩

theorem shared (hs : Spans S) (hd : d.Free p) :
    ∃ W ∈ labels S 10, d.region p ⊆ W ∧ e.region q ⊆ W := by
  obtain ⟨F,hf,hl⟩ := hd
  have hv := h.inside.valid
  have hc := hv.three_smooth_rows hf hl
  rw [hv.card] at hc
  have ht : Eligible S 10 F := ⟨hf.1,hl,by have := hv.five; omega⟩
  refine ⟨smoothSet S F,mem_labels.mpr ⟨F,ht,rfl⟩,hv.row_smooth hf hl,?_⟩
  obtain ⟨b,c,i,j,hi,hj,hh⟩ := h
  have hf' : Supports p (if b then d.flip else d).partners F := by
    cases b <;> simpa only [Bool.false_eq_true,ite_true,ite_false,Run.partners_flip] using hf
  have hr := hi.transverse_inside hs hj hf' hl (by
    cases b <;> cases c <;> exact hh)
  cases c
  · exact hr
  change e.flip.region q ⊆ _ at hr
  rwa [Run.region_flip] at hr

theorem labelled (hs : Spans S) (hd : (p,d) ∈ L) (he : (q,e) ∈ L)
    (hf : d.Free p ∨ e.Free q) :
    ∃ W ∈ labels S 10, Reciprocal S (onLabel S L W) (p,q) := by
  have hh : ∃ W ∈ labels S 10, d.region p ⊆ W ∧ e.region q ⊆ W := by
    rcases hf with hf|hf
    · exact h.shared hs hf
    obtain ⟨W,ha,hb,hc⟩ := h.swap.shared hs hf
    exact ⟨W,ha,hc,hb⟩
  obtain ⟨W,ha,hb,hc⟩ := hh
  exact ⟨W,ha,d,e,mem_filter.mpr ⟨hd,h.inside.valid,hb⟩,
    mem_filter.mpr ⟨he,h.swap.inside.valid,hc⟩,h.inside,h.swap.inside⟩

end Crossed

end Orchard.RealRows

#print axioms Orchard.RealRows.Run.Valid.free
#print axioms Orchard.RealRows.Crossed.shared
#print axioms Orchard.RealRows.Crossed.labelled
