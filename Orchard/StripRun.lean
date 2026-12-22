import Orchard.StripPaths

/-!
# A retained run in incidence coordinates

Columns have zero-based indices. Both first rows are fixed along the
whole run. Each five-column window may choose either side for its
second row, with a fresh point on that side. No equation or algebraic
completion is part of these data.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {S : Finset Point} {p q r s : Point} {i j : ℕ}

theorem Regular.mem_iff (h : Regular S p q r) (hs : s ∈ S) :
    s ∈ line p q ↔ s = p ∨ s = q ∨ s = r := by
  constructor
  · intro hm
    by_cases he : s = p
    · exact Or.inl he
    by_cases he' : s = q
    · exact Or.inr (Or.inl he')
    exact Or.inr (Or.inr (Regular.unique
      ⟨h.p_mem,h.q_mem,hs,h.pq,Ne.symm he,Ne.symm he',hm,h.card⟩ h))
  · rintro (rfl | rfl | rfl)
    · exact left_mem_line _ _
    · exact right_mem_line _ _
    · exact h.col

structure Run where
  m : ℕ
  q : ℕ → Point
  r : ℕ → Point
  u : Point
  v : Point

namespace Run

def partners (d : Run) : Finset Point :=
  (Finset.range d.m).image d.q ∪ (Finset.range d.m).image d.r

def OuterAt (S : Finset Point) (q r : ℕ → Point) (i : ℕ) (w : Point) : Prop :=
  Regular S w (q (i+2)) (r i) ∧
  Regular S w (q (i+3)) (r (i+1)) ∧
  Regular S w (q (i+4)) (r (i+2))

def Outer (S : Finset Point) (q r : ℕ → Point) (i : ℕ) : Prop :=
  ∃ w, OuterAt S q r i w

structure Valid (d : Run) (S : Finset Point) (p : Point) : Prop where
  five : 5 ≤ d.m
  central : ∀ i, i < d.m → Regular S p (d.q i) (d.r i)
  distinct : ∀ i j, i < d.m → j < d.m → i ≠ j → line p (d.q i) ≠ line p (d.q j)
  plus : ∀ i, i+1 < d.m → Regular S d.u (d.q (i+1)) (d.r i)
  minus : ∀ i, i+1 < d.m → Regular S d.v (d.r (i+1)) (d.q i)
  outer : ∀ i, i+4 < d.m → Outer S d.q d.r i ∨ Outer S d.r d.q i

def flip (d : Run) : Run := ⟨d.m,d.r,d.q,d.v,d.u⟩

@[simp] theorem flip_flip (d : Run) : d.flip.flip = d := rfl

@[simp] theorem partners_flip (d : Run) : d.flip.partners = d.partners := union_comm _ _

variable {d : Run}

theorem q_mem (h : i < d.m) : d.q i ∈ d.partners :=
  mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_range.mpr h)))

theorem r_mem (h : i < d.m) : d.r i ∈ d.partners :=
  mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_range.mpr h)))

theorem partners_cases {x : Point} (hx : x ∈ d.partners) :
    (∃ i, i < d.m ∧ d.q i = x) ∨ ∃ i, i < d.m ∧ d.r i = x := by
  simpa only [partners,mem_union,mem_image,mem_range] using hx

namespace Valid

variable (h : d.Valid S p)
include h

theorem direction (hi : i < d.m) : line p (d.q i) = line p (d.r i) := by
  have hr := h.central i hi
  exact line_unique ⟨p,d.q i,hr.pq,rfl⟩ (left_mem_line _ _)
    (show d.r i ∈ line p (d.q i) from hr.col) hr.pr

theorem flip : d.flip.Valid S p where
  five := h.five
  central i hi := (h.central i hi).swap_last
  distinct i j hi hj hn := by
    change line p (d.r i) ≠ line p (d.r j)
    rw [← h.direction hi,← h.direction hj]
    exact h.distinct i j hi hj hn
  plus := h.minus
  minus := h.plus
  outer i hi := (h.outer i hi).symm

theorem q_ne (hi : i < d.m) (hj : j < d.m) (hne : i ≠ j) : d.q i ≠ d.q j :=
  fun he => h.distinct i j hi hj hne (congrArg (line p) he)

theorem r_ne (hi : i < d.m) (hj : j < d.m) (hne : i ≠ j) : d.r i ≠ d.r j :=
  h.flip.q_ne hi hj hne

theorem qr_ne (hi : i < d.m) (hj : j < d.m) : d.q i ≠ d.r j := by
  by_cases he : i = j
  · subst j
    exact (h.central i hi).qr
  · exact fun he' => h.distinct i j hi hj he
      ((congrArg (line p) he').trans (h.direction hj).symm)

theorem card : d.partners.card = 2*d.m := by
  have hi : Set.InjOn d.q ↑(Finset.range d.m) := by
    intro i hi j hj he
    exact by_contra fun hn => h.q_ne (mem_range.mp hi) (mem_range.mp hj) hn he
  have hj : Set.InjOn d.r ↑(Finset.range d.m) := by
    intro i hi j hj he
    exact by_contra fun hn => h.r_ne (mem_range.mp hi) (mem_range.mp hj) hn he
  have hd : Disjoint ((Finset.range d.m).image d.q) ((Finset.range d.m).image d.r) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    exact h.qr_ne (mem_range.mp hi) (mem_range.mp hj) he.symm
  rw [partners,card_union_of_disjoint hd,card_image_of_injOn hi,card_image_of_injOn hj,
    card_range,two_mul]

theorem pairs : ∀ x ∈ d.partners, ∃ y ∈ d.partners, Regular S p x y := by
  intro x hx
  rcases partners_cases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ⟨d.r i,r_mem hi,h.central _ hi⟩
  · exact ⟨d.q i,q_mem hi,(h.central _ hi).swap_last⟩

end Valid
end Run

structure ArrangementRuns (S : Finset Point) where
  runs : Point → List Run
  valid : ∀ p ∈ S, ∀ d ∈ runs p, d.Valid S p

end Orchard.RealRows

#print axioms Orchard.RealRows.Run.Valid.flip
#print axioms Orchard.RealRows.Run.Valid.card
#print axioms Orchard.RealRows.Run.Valid.pairs
