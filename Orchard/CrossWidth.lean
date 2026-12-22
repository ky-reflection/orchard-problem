import Orchard.StripTotal
import Orchard.CubicUpper

/-!
# Reciprocal strip scores on a real line-free cubic

The score needs geometric evidence only when it is nonzero.
Ten shared points transfer the original support to the transverse
strip, even if that strip initially used a reducible equation.
The group model is constructed on the smooth original points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {S : Finset Point} {p x : Point} {d e : Run} {F : Form ℝ} {i j n : ℕ}

def CrossScore (S : Finset Point) (p x : Point) (d : Run) (n : ℕ) : Prop :=
  n ≠ 0 → ∃ b : Bool, ∃ e i j,
    Interior S p x (if b then d.flip else d) i ∧ Interior S x p e j ∧
    ((0 < i ∧ i+3 < d.m) ∨ (0 < j ∧ j+3 < e.m)) ∧ n ≤ e.m

theorem Interior.transverse_inside (h : Interior S p x d i) (hs : Spans S)
    (he : Interior S x p e j) (hf : Supports p d.partners F) (hl : F.noLine)
    (hh : (0 < i ∧ i+3 < d.m) ∨ (0 < j ∧ j+3 < e.m)) :
    e.region x ⊆ smoothSet S F := by
  let A := d.region p ∩ e.region x
  have ha : 10 ≤ A.card := by
    rcases hh with h'|h'
    · exact h.transverse_ten hs he h'.1 h'.2
    rw [show A = e.region x ∩ d.region p from inter_comm _ _]
    exact he.transverse_ten hs h h'.1 h'.2
  have hr : d.region p ⊆ smoothSet S F := h.valid.row_smooth hf hl
  have hx := (mem_smoothSet.mp (hr h.centered.2.1)).2.1
  have hs' : Supports x A F :=
    ⟨hf.1,hx,fun _ ht => (mem_smoothSet.mp (hr (mem_inter.mp ht).1)).2.1⟩
  have sub : A ⊆ S := inter_subset_left.trans (hr.trans (smoothSet_subset _ _))
  obtain ⟨G,hg,hu,hv⟩ := he.valid.row_equation
  have hg' : Supports x A G := by
    refine ⟨hg.1,hg.2.1,?_⟩
    intro t ht
    rcases mem_union.mp (mem_inter.mp ht).2 with ht|ht
    · exact hg.2.2 _ ht
    simp only [Run.rows,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    exacts [hg.2.1,hu,hv]
  exact he.valid.row_smooth
    ⟨hf.1,hx,fun _ ht => hs'.transfer hl sub ha hg' (hg.2.2 _ ht)⟩ hl

theorem CrossScore.return_at (h : CrossScore S p x d n) (hs : Spans S)
    (hf : Supports p d.partners F) (hl : F.noLine) : ReturnAt S (smoothSet S F) p x d n := by
  intro hn
  obtain ⟨b,e,i,j,hi,hj,hh,hc⟩ := h hn
  cases b
  · exact ⟨⟨i,.inl hi⟩,e,j,hj,hi.transverse_inside hs hj hf hl hh,hc⟩
  have hf' : Supports p d.flip.partners F := by rwa [Run.partners_flip]
  exact ⟨⟨i,.inr hi⟩,e,j,hj,hi.transverse_inside hs hj hf' hl hh,hc⟩

namespace Run.Valid

variable (h : d.Valid S p)
include h

theorem sum_centered (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, CrossScore S p x d (f x)) (t : ℕ) :
    2 * (∑ i ∈ Ico t (d.m-t), (f (d.q i) + f (d.r i))) + (d.m-2*t)*(3*d.m+2) ≤
      (d.m-2*t)*(3*(smoothSet S F).card) := by
  let C : Curve := ⟨F,hf.1,hl⟩
  have hi : d.region p ⊆ smoothSet S F := h.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup o (medial C)
  have hm : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨h,group_model o (medial C) S,hi⟩
  exact hm.sum_centered hs f (fun x hx => (he x hx).return_at hs hf hl) t

theorem sum_transverse (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (f : Point → ℕ) (he : ∀ x ∈ d.partners, CrossScore S p x d (f x)) :
    2 * (∑ x ∈ d.partners, f x) + d.m*(3*d.m+2) ≤ d.m*(3*(smoothSet S F).card) := by
  have hu := h.sum_centered hs hf hl f he 0
  rw [Nat.sub_zero,Nat.Ico_zero_eq_range] at hu
  rw [h.sum_partners f]
  exact hu

end Run.Valid
end Orchard.RealRows

#print axioms Orchard.RealRows.Interior.transverse_inside
#print axioms Orchard.RealRows.CrossScore.return_at
#print axioms Orchard.RealRows.Run.Valid.sum_centered
#print axioms Orchard.RealRows.Run.Valid.sum_transverse
