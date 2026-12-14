import Orchard.CrossTips

/-!
# The intrinsic nine-point hexagon and its two possible extensions

An interior run supplies the entire neighbourhood of the central
pair. One more column on either side supplies a second completion.
Two extra columns, one on each side, account for both completions.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open Orchard.Dual (Spans IsBase)

variable {S : Finset Point} {p q t b c z x : Point} {d : Run} {i : ℕ}

structure Interior (S : Finset Point) (p q : Point) (d : Run) (i : ℕ) : Prop where
  valid : d.Valid S p
  traced : d.Traced S p
  bound : i+2 < d.m
  partner : d.q (i+1) = q

namespace Interior

variable (h : Interior S p q d i)
include h

theorem regular : Regular S p q (d.r (i+1)) := by
  rw [← h.partner]
  exact h.valid.central (i+1) (by have := h.bound; omega)

theorem prior : Tip S p q (d.r i) (d.q i) d.u := by
  rw [← h.partner]
  exact Run.prior_tip h.valid h.traced h.bound

theorem after : Tip S p q (d.r (i+2)) (d.q (i+2)) d.v := by
  rw [← h.partner]
  exact Run.after_tip h.valid h.traced h.bound

theorem bases (hs : Spans S) (ht : IsBase S p q t) : t = d.r i ∨ t = d.r (i+2) := by
  have hi := h.bound
  exact IsBase.pair hs h.regular h.prior.base h.after.base
    (h.valid.r_ne (by omega) hi (by omega)) ht

theorem centered : p ∈ d.region p ∧ q ∈ d.region p ∧ d.r (i+1) ∈ d.region p := by
  have hi := h.bound
  rw [← h.partner]
  exact ⟨mem_union_right _ (by simp [Run.rows]),mem_union_left _ (Run.q_mem (by omega)),
    mem_union_left _ (Run.r_mem (by omega))⟩

theorem has_tip (hs : Spans S) (ht : Tip S p q t b c) :
    t ∈ d.region p ∧ b ∈ d.region p ∧ c ∈ d.region p := by
  have hi := h.bound
  rcases h.bases hs ht.base with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := ht.unique h.prior
    exact ⟨mem_union_left _ (Run.r_mem (by omega)),mem_union_left _ (Run.q_mem (by omega)),
      mem_union_right _ (by simp [Run.rows])⟩
  obtain ⟨rfl,rfl⟩ := ht.unique h.after
  exact ⟨mem_union_left _ (Run.r_mem hi),mem_union_left _ (Run.q_mem hi),
    mem_union_right _ (by simp [Run.rows])⟩

theorem extends_one : ∃ t z, Second S p q t z ∧ z ∈ d.region p := by
  have hi := h.bound
  rw [← h.partner]
  by_cases he : 0 < i
  · exact ⟨_,_,Run.prior_second h.valid h.traced hi he,
      mem_union_left _ (Run.r_mem (by omega))⟩
  have := h.valid.five
  exact ⟨_,_,Run.after_second h.valid h.traced (i := i) (by omega),
    mem_union_left _ (Run.r_mem (by omega))⟩

theorem takes_second (hs : Spans S) (h₀ : 0 < i) (h₁ : i+3 < d.m) (hz : Second S p q t z) :
    ∃ j, j < d.m ∧ (j < i ∨ i+2 < j) ∧ d.r j = z := by
  obtain ⟨b,c,ht,hc⟩ := hz
  rcases h.bases hs ht.base with rfl|rfl
  · have h' : Second S p q (d.r i) (d.r (i-1)) := by
      rw [← h.partner]
      exact Run.prior_second h.valid h.traced h.bound h₀
    exact ⟨i-1,by omega,.inl (by omega),h'.unique ⟨_,_,ht,hc⟩⟩
  have h' : Second S p q (d.r (i+2)) (d.r (i+3)) := by
    rw [← h.partner]
    exact Run.after_second h.valid h.traced h₁
  exact ⟨i+3,h₁,.inr (by omega),h'.unique ⟨_,_,ht,hc⟩⟩

end Interior
end Orchard.RealRows

#print axioms Orchard.RealRows.Interior.has_tip
#print axioms Orchard.RealRows.Interior.extends_one
#print axioms Orchard.RealRows.Interior.takes_second
