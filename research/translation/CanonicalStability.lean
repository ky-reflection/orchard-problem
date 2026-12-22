import research.translation.PComplete
import research.translation.EditDefect

/-! Canonical stability on the full range of Theorem C.
Uniqueness is on normalized sets, independent of curve or origin. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)

variable {S A : Finset Point} {H H' : Finset Homogeneous} {b : ℕ}

/-- The original radius, with no reverse inequality inside the uniqueness test. -/
def NearParent (S : Finset Point) (H : Finset Homogeneous) :=
  Parent H ∧ edits S H ≤ 1254 * budget S

def StatementPlus : Prop :=
  ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card → InRange S →
    (∃! H : Finset Homogeneous, NearParent S H) ∧
    ∀ K : Finset Homogeneous, Parent K → defects S ≤ S.card + 2*S.card*edits S K

theorem canonical (hn : 60000^3 ≤ S.card) (hr : InRange S)
    (c : Conclusion S) : ∃! H, NearParent S H := by
  obtain ⟨H,p,e⟩ := c
  exact ⟨H,⟨p,e⟩,fun _ h => unique_in_ball (canonical_size hn hr) h.1 p h.2 e⟩

/-- The equivalence uses the original statement as an input in the forward
direction. It does not rely on having proofs of both sides. -/
theorem statement_iff_plus : Statement ↔ StatementPlus := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨max N (60000^3),fun S hn hr =>
      ⟨canonical ((le_max_right _ _).trans hn) hr (h S ((le_max_left _ _).trans hn) hr),
        fun _ p => edit_bound S p⟩⟩
  rintro ⟨N,h⟩
  refine ⟨N,fun S hn hr => ?_⟩
  obtain ⟨H,u,_⟩ := (h S hn hr).1
  exact ⟨H,u.1,u.2⟩

theorem theorem_C_plus : StatementPlus := statement_iff_plus.mp theorem_C

/-- Any different parent must be outside a larger ball, even when its
number of holes is unconstrained. -/
theorem NearParent.separation (h : NearParent S H) (hn : 60000^3 ≤ S.card)
    (hr : InRange S) (p : Parent H') (ne : H' ≠ H) :
    S.card < 10*edits S H' + 20 := by
  by_contra! e
  have large := canonical_size hn hr
  apply ne
  exact unique_in_ball (b := max (1254 * budget S) (edits S H')) (by omega) p h.1
    (le_max_right _ _) (h.2.trans (le_max_left _ _))

/-- Minimum over *all* projective parents. Use the minimum only after
exhibiting an actual parent in the relevant class. -/
def editDistance (S : Finset Point) : ℕ :=
  sInf {d : ℕ | ∃ H, Parent H ∧ edits S H = d}

theorem NearParent.nearest (h : NearParent S H) (hn : 60000^3 ≤ S.card)
    (hr : InRange S) (p : Parent H') (ne : H' ≠ H) :
    1254 * budget S < edits S H' := by
  have := h.separation hn hr p ne
  have := canonical_size hn hr
  omega

theorem NearParent.distance (h : NearParent S H) (hn : 60000^3 ≤ S.card)
    (hr : InRange S) : editDistance S = edits S H := by
  have hm : edits S H ∈ {d : ℕ | ∃ K, Parent K ∧ edits S K = d} := ⟨H,h.1,rfl⟩
  unfold editDistance
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_,hm⟩
  rintro _ ⟨K,p,rfl⟩
  by_cases e : K = H
  · rw [e]
  exact h.2.trans (h.nearest hn hr p e).le

theorem NearParent.is_unique_nearest (h : NearParent S H) (hn : 60000^3 ≤ S.card)
    (hr : InRange S) : ∃! K, Parent K ∧ edits S K = editDistance S := by
  refine ⟨H,⟨h.1,(h.distance hn hr).symm⟩,?_⟩
  rintro K ⟨p,e⟩
  exact unique_in_ball (canonical_size hn hr) p h.1
    (by rw [e,h.distance hn hr]; exact h.2) h.2

#print axioms theorem_C_plus

end Orchard.RealRows.TheoremC
