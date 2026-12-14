import Orchard.CrossWidth


/-!
# The longest strip covering a given partner at depth two

Only the nonnegative width of the best occurrence enters the
point-pair count. Thus overlap or repetition in the list does not
require any choice of mutually disjoint representatives.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

variable {S : Finset Point} {p x : Point} {d : Run}

def Run.Inside (d : Run) (S : Finset Point) (p x : Point) : Prop :=
  ∃ b : Bool, ∃ i, Interior S p x (if b then d.flip else d) i

def Run.Deep (d : Run) (S : Finset Point) (p x : Point) : Prop :=
  ∃ b : Bool, ∃ i, Interior S p x (if b then d.flip else d) i ∧ 0 < i ∧ i+3 < d.m

theorem Run.inside_pair (h : d.Valid S p) (ht : d.Traced S p) {i : ℕ}
    (hi : i ∈ Ico 1 (d.m-1)) : d.Inside S p (d.q i) ∧ d.Inside S p (d.r i) := by
  rw [mem_Ico] at hi
  have he : i-1+1=i := by omega
  exact ⟨⟨false,i-1,⟨h,ht,by change i-1+2 < d.m; omega,congrArg d.q he⟩⟩,
    ⟨true,i-1,⟨h.flip,ht.flip,by change i-1+2 < d.m; omega,congrArg d.r he⟩⟩⟩

theorem Run.deep_pair (h : d.Valid S p) (ht : d.Traced S p) {i : ℕ}
    (hi : i ∈ Ico 2 (d.m-2)) : d.Deep S p (d.q i) ∧ d.Deep S p (d.r i) := by
  rw [mem_Ico] at hi
  have he : i-1+1=i := by omega
  exact ⟨⟨false,i-1,⟨h,ht,by change i-1+2 < d.m; omega,congrArg d.q he⟩,by omega,by omega⟩,
    ⟨true,i-1,⟨h.flip,ht.flip,by change i-1+2 < d.m; omega,congrArg d.r he⟩,by omega,by omega⟩⟩

theorem Run.Valid.trimmed (h : d.Valid S p) (f : Point → ℕ) {t r : ℕ} (ht : 2*t ≤ d.m)
    (hm : ∀ i ∈ Ico t (d.m-t), r ≤ f (d.q i) ∧ r ≤ f (d.r i)) :
    (2*d.m-4*t)*r ≤ ∑ x ∈ d.partners, f x := by
  rw [h.sum_partners f]
  have hs : Ico t (d.m-t) ⊆ range d.m := fun i hi => mem_range.mpr (by
    have := (mem_Ico.mp hi).2
    omega)
  apply le_trans _ (sum_le_sum_of_subset hs)
  have hu := sum_le_sum (s := Ico t (d.m-t)) fun i hi =>
    Nat.add_le_add (hm i hi).1 (hm i hi).2
  rw [sum_const,smul_eq_mul,Nat.card_Ico,← two_mul,← mul_assoc,
    show (d.m-t-t)*2=2*d.m-4*t by omega] at hu
  exact hu

namespace ArrangementRuns

variable (c : ArrangementRuns S)

def heights (p x : Point) := (c.runs p).toFinset.filter fun d => d.Deep S p x

def height (p x : Point) := (c.heights p x).sup Run.m

theorem height_ge (hd : d ∈ c.runs p) (he : d.Deep S p x) : d.m ≤ c.height p x :=
  le_sup (f := Run.m) (mem_filter.mpr ⟨List.mem_toFinset.mpr hd,he⟩)

theorem height_at (he : c.height p x ≠ 0) :
    ∃ e j, Interior S p x e j ∧ 0 < j ∧ j+3 < e.m ∧ c.height p x = e.m := by
  have hp : (c.heights p x).Nonempty := by
    by_contra hn
    exact he (by rw [height,not_nonempty_iff_eq_empty.mp hn,sup_empty]; rfl)
  obtain ⟨d,hd,h⟩ := exists_mem_eq_sup (c.heights p x) hp Run.m
  obtain ⟨b,i,hi,h₀,h₁⟩ := (mem_filter.mp hd).2
  cases b
  · exact ⟨d,i,hi,h₀,h₁,h⟩
  exact ⟨d.flip,i,hi,h₀,h₁,h⟩

def reciprocal (p : Point) (d : Run) (x : Point) : ℕ :=
  if d.Inside S p x then c.height x p else 0

theorem reciprocal_cross (p : Point) (d : Run) (x : Point) :
    CrossScore S p x d (c.reciprocal p d x) := by
  unfold reciprocal
  split
  · rename_i h
    obtain ⟨b,i,hi⟩ := h
    intro hn
    obtain ⟨e,j,hj,h₀,h₁,he⟩ := c.height_at hn
    exact ⟨b,e,i,j,hi,hj,.inr ⟨h₀,h₁⟩,he.le⟩
  exact fun he => (he rfl).elim

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.Run.Valid.trimmed
#print axioms Orchard.RealRows.ArrangementRuns.height_at
#print axioms Orchard.RealRows.ArrangementRuns.reciprocal_cross
