import Orchard.RealAdapters
import triples.orchard_smooth
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite incidence rows from real cubics

The row labels are subsets of the original points. Each label is the
entire set of smooth original zeros of a full cubic containing no affine
line. This gives a finite family before any price or cut is chosen.
For a cutoff of ten or more the labels identify equations up to scaling.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane

variable {F G : Form ℝ} {S : Finset Point} {d : ℕ} {p : Point}

/-- Equality of cubic functions up to one nonzero scalar. -/
def Proportional (F G : Form ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : ℝ, F.value x y = c * G.value x y

theorem proportional_iff : Proportional F G ↔ ¬ differentForms F G := by
  constructor
  · rintro ⟨c,hc,h⟩ hn
    obtain ⟨x,y,hxy⟩ := hn 1 c one_ne_zero hc
    exact hxy (by rw [one_mul, h])
  · intro h
    by_contra hp
    apply h
    intro a b ha hb
    by_contra hn
    apply hp
    refine ⟨b / a, div_ne_zero hb ha, ?_⟩
    intro x y
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, mul_div_cancel₀ _ ha]
    by_contra hxy
    exact hn ⟨x,y,hxy⟩

/-- The centered difference with two step sizes cancels the cubic term. -/
theorem dx_identity (F : Form ℝ) (x y : ℝ) :
    12 * F.dx x y = 8 * (F.value (x+1) y - F.value (x-1) y) -
      (F.value (x+2) y - F.value (x-2) y) := by
  unfold Form.dx Form.value
  ring1

theorem dy_identity (F : Form ℝ) (x y : ℝ) :
    12 * F.dy x y = 8 * (F.value x (y+1) - F.value x (y-1)) -
      (F.value x (y+2) - F.value x (y-2)) := by
  unfold Form.dy Form.value
  ring1

theorem dx_scale {c : ℝ} (h : ∀ x y, F.value x y = c * G.value x y) (x y : ℝ) :
    F.dx x y = c * G.dx x y := by
  apply mul_left_cancel₀ (show (12 : ℝ) ≠ 0 by norm_num)
  rw [dx_identity, mul_left_comm (12 : ℝ) c, dx_identity]
  simp only [h]
  ring1

theorem dy_scale {c : ℝ} (h : ∀ x y, F.value x y = c * G.value x y) (x y : ℝ) :
    F.dy x y = c * G.dy x y := by
  apply mul_left_cancel₀ (show (12 : ℝ) ≠ 0 by norm_num)
  rw [dy_identity, mul_left_comm (12 : ℝ) c, dy_identity]
  simp only [h]
  ring1

theorem Proportional.smooth_iff (h : Proportional F G) (p : Point) :
    F.smooth p ↔ G.smooth p := by
  obtain ⟨c,hc,he⟩ := h
  simp only [Form.smooth, dx_scale he, dy_scale he, ne_eq, mul_eq_zero, hc, false_or]

theorem Proportional.zero_iff (h : Proportional F G) (p : Point) :
    F.value p.1 p.2 = 0 ↔ G.value p.1 p.2 = 0 := by
  obtain ⟨c,hc,he⟩ := h
  rw [he, mul_eq_zero_iff_left hc]

def smoothSet (S : Finset Point) (F : Form ℝ) : Finset Point :=
  S.filter fun p => F.value p.1 p.2 = 0 ∧ F.smooth p

@[simp] theorem mem_smoothSet :
    p ∈ smoothSet S F ↔ p ∈ S ∧ F.value p.1 p.2 = 0 ∧ F.smooth p :=
  Finset.mem_filter

theorem smoothSet_subset (S : Finset Point) (F : Form ℝ) : smoothSet S F ⊆ S :=
  Finset.filter_subset _ _

theorem Proportional.smoothSet_eq (h : Proportional F G) (S : Finset Point) :
    smoothSet S F = smoothSet S G := by
  ext p
  rw [mem_smoothSet, mem_smoothSet, h.zero_iff p, h.smooth_iff p]

/-- Ten common smooth originals determine the equation up to scaling.
    Only the first equation needs to have no line. -/
theorem proportional_of_subset (hF : F.full) (hl : F.noLine) (hG : G.full)
    (h₁₀ : 10 ≤ (smoothSet S F).card) (h : smoothSet S F ⊆ smoothSet S G) :
    Proportional F G := by
  apply proportional_iff.mpr
  intro hne
  have hc := affine_nine many_ordered hF hl hG hne
    (smoothSet S F).toList (Finset.nodup_toList _) (by
      intro p hp
      have hm := Finset.mem_toList.mp hp
      exact ⟨(mem_smoothSet.mp hm).2.1, (mem_smoothSet.mp (h hm)).2.1⟩)
  rw [Finset.length_toList] at hc
  omega

def Eligible (S : Finset Point) (d : ℕ) (F : Form ℝ) : Prop :=
  F.full ∧ F.noLine ∧ d ≤ (smoothSet S F).card

def labels (S : Finset Point) (d : ℕ) : Finset (Finset Point) :=
  S.powerset.filter fun A => ∃ F : Form ℝ, Eligible S d F ∧ smoothSet S F = A

theorem mem_labels {A : Finset Point} :
    A ∈ labels S d ↔ ∃ F : Form ℝ, Eligible S d F ∧ smoothSet S F = A := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨F, hF, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (smoothSet_subset _ _), F, hF, rfl⟩

/-- A label is already a subset of S. No default equation is needed. -/
abbrev Label (S : Finset Point) (d : ℕ) := ↥(labels S d)

def index (h : Eligible S d F) : Label S d :=
  ⟨smoothSet S F, mem_labels.mpr ⟨F, h, rfl⟩⟩

theorem index_eq_iff (hd : 10 ≤ d) (h : Eligible S d F) (g : Eligible S d G) :
    index h = index g ↔ Proportional F G := by
  constructor
  · intro he
    have hu : smoothSet S F = smoothSet S G := congrArg Subtype.val he
    exact proportional_of_subset h.1 h.2.1 g.1 (hd.trans h.2.2) hu.subset
  · intro he
    exact Subtype.ext (he.smoothSet_eq S)

def equation (A : Label S d) : Form ℝ := Classical.choose (mem_labels.mp A.property)

theorem spec (A : Label S d) :
    Eligible S d (equation A) ∧ smoothSet S (equation A) = A.val :=
  Classical.choose_spec (mem_labels.mp A.property)

theorem index_equation (A : Label S d) : index (spec A).1 = A :=
  Subtype.ext (spec A).2

/-- Any actual eligible equation represents exactly one row. -/
theorem representative (hd : 10 ≤ d) (h : Eligible S d F) :
    Proportional F (equation (index h)) :=
  (index_eq_iff hd h (spec (index h)).1).mp (index_equation (index h)).symm

theorem different {A B : Label S d} (h : A ≠ B) :
    differentForms (equation A) (equation B) := by
  by_contra he
  have hs := (proportional_iff.mpr he).smoothSet_eq S
  rw [(spec A).2, (spec B).2] at hs
  exact h (Subtype.ext hs)

theorem subset (A : Label S d) : A.val ⊆ S := by
  rw [← (spec A).2]
  exact smoothSet_subset _ _

def size (A : Label S d) : ℤ := A.val.card

def mark (A : Label S d) (p : Point) : ℤ := if p ∈ A.val then 1 else 0

theorem mark_iff (A : Label S d) (p : Point) :
    mark A p = 1 ↔ p ∈ S ∧ (equation A).value p.1 p.2 = 0 ∧ (equation A).smooth p := by
  rw [← mem_smoothSet, (spec A).2]
  simp [mark]

theorem large (hd : 10 ≤ d) (A : Label S d) : 9 < size A := by
  have h := (spec A).1.2.2
  rw [(spec A).2] at h
  unfold size
  omega

theorem mass (A : Label S d) : OrchardLosses.total S.toList (mark A) = size A := by
  let f := fun p => decide (p ∈ A.val)
  have he : (S.toList.filter f).toFinset = A.val := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, f, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨subset A h, h⟩⟩
  have hl : (S.toList.filter f).length = A.val.card := by
    rw [← List.toFinset_card_of_nodup (S.nodup_toList.filter f), he]
  have ht := (OrchardLosses.row_ones f S.toList).symm
  unfold OrchardLosses.row at ht
  rw [hl] at ht
  unfold mark size
  simpa only [f, decide_eq_true_eq] using ht

def indices (S : Finset Point) (d : ℕ) : List (Label S d) := (labels S d).attach.toList

theorem mem_indices (A : Label S d) : A ∈ indices S d :=
  Finset.mem_toList.mpr (Finset.mem_attach _ A)

/-- The same equations and marks also work on any selection of distinct labels. -/
theorem rows_of_nodup {C : List (Label S d)} (h : C.Nodup) :
    Rows C S.toList size mark equation id where
  labels := h
  points := by simpa using S.nodup_toList
  full := fun A _ => (spec A).1.1
  line := fun A _ => (spec A).1.2.1
  distinct := fun _ _ _ _ h => different h
  size := fun A _ => mass A
  binary := by
    intro A _ p _
    unfold mark
    split <;> simp
  selected := fun A _ p _ h => ((mark_iff A p).mp h).2.1

theorem rows (S : Finset Point) (d : ℕ) :
    Rows (indices S d) S.toList size mark equation id :=
  rows_of_nodup (Finset.nodup_toList _)

theorem matrix_of_nodup {C : List (Label S d)} (h : C.Nodup) :
    OrchardIncidence.Matrix C S.toList size mark :=
  (rows_of_nodup h).ordered_matrix

theorem matrix (S : Finset Point) (d : ℕ) :
    OrchardIncidence.Matrix (indices S d) S.toList size mark :=
  (rows S d).ordered_matrix

theorem certificate (hd : 10 ≤ d) {N : ℤ} (hN : (S.card : ℤ) ≤ N) :
    ∃ (w : Label S d → ℤ) (c T : ℤ),
      OrchardIncidence.Certificate (indices S d) size w N c T :=
  (rows S d).ordered_certificate (fun A _ => large hd A)
    (by rwa [Finset.length_toList])

theorem inter_card_le {A B : Label S d} (hne : A ≠ B) :
    (A.val ∩ B.val).card ≤ 9 := by
  have hc := affine_nine many_ordered (spec A).1.1 (spec A).1.2.1 (spec B).1.1
    (different hne) (A.val ∩ B.val).toList (Finset.nodup_toList _) (by
      intro p hp
      have hm := Finset.mem_inter.mp (Finset.mem_toList.mp hp)
      rw [← (spec A).2, ← (spec B).2] at hm
      exact ⟨(mem_smoothSet.mp hm.1).2.1, (mem_smoothSet.mp hm.2).2.1⟩)
  rwa [Finset.length_toList] at hc

theorem sum_sizes_le {A B : Label S d} (hne : A ≠ B) :
    size A + size B ≤ (S.card : ℤ) + 9 := by
  have h₁ := Finset.card_le_card (Finset.union_subset (subset A) (subset B))
  have h₂ := Finset.card_union_add_card_inter A.val B.val
  have h₃ := inter_card_le hne
  unfold size
  omega

/-- The eighth common mark closes all remaining intersections of the
    first two rows. Smooth completeness is automatic for the exact marks. -/
theorem smooth_closed {A B C : Label S d} (hne : A ≠ B)
    (h8 : 8 ≤ (overlap mark A B C S.toList).length)
    (hp : p ∈ S) (ha : mark A p = 1) (hb : mark B p = 1) : mark C p = 1 :=
  (rows S d).smooth_closed many_ordered (mem_indices A) (mem_indices B) (mem_indices C)
    hne h8 (fun q hq hv hs => (mark_iff C q).mpr ⟨Finset.mem_toList.mp hq, hv, hs⟩)
    (Finset.mem_toList.mpr hp) ha hb

/-- Largest smooth population, with zero for an empty family. -/
def largest (S : Finset Point) (d : ℕ) : ℕ := (labels S d).sup Finset.card

theorem le_largest (A : Label S d) : A.val.card ≤ largest S d :=
  Finset.le_sup (f := Finset.card) A.property

theorem largest_le (S : Finset Point) (d : ℕ) : largest S d ≤ S.card :=
  Finset.sup_le fun A hA => Finset.card_le_card (subset (S := S) (d := d) ⟨A,hA⟩)

theorem largest_empty (h : labels S d = ∅) : largest S d = 0 := by
  simp [largest, h]

theorem largest_attained (h : (labels S d).Nonempty) :
    ∃ A : Label S d, A.val.card = largest S d := by
  obtain ⟨A,hA,e⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨⟨A,hA⟩, e.symm⟩

end Orchard.RealRows

#print axioms Orchard.RealRows.index_eq_iff
#print axioms Orchard.RealRows.representative
#print axioms Orchard.RealRows.mark_iff
#print axioms Orchard.RealRows.rows
#print axioms Orchard.RealRows.matrix_of_nodup
#print axioms Orchard.RealRows.matrix
#print axioms Orchard.RealRows.sum_sizes_le
#print axioms Orchard.RealRows.certificate
#print axioms Orchard.RealRows.smooth_closed
#print axioms Orchard.RealRows.largest_attained
