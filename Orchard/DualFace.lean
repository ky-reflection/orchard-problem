import Orchard.DualFlip

/-!
# A regular triangular neighbourhood

A patch of radius d checks the actual chambers reached in at most d
crossings. Faces carry ordered names for their three distinct sides.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

def Good (S A : Finset Point) : Prop :=
  Tri S A ∧ ∀ p ∈ sides S A, ∀ q ∈ sides S A, p ≠ q →
    (pointsOn S (line p q)).card = 3

def Patch (S A : Finset Point) : ℕ → Prop
  | 0 => Good S A
  | d+1 => Good S A ∧ ∀ p ∈ sides S A, Patch S (flip A p) d

structure Face (S A : Finset Point) (p q r : Point) : Prop where
  tri : Tri S A
  first : p ∈ sides S A
  second : q ∈ sides S A
  third : r ∈ sides S A
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r

variable {S A : Finset Point} {p q r s t : Point} {d : ℕ}

theorem Patch.good (h : Patch S A d) : Good S A := by
  cases d with
  | zero => exact h
  | succ _ => exact h.1

theorem Patch.tri (h : Patch S A d) : Tri S A := h.good.1

theorem Patch.cross (h : Patch S A (d+1)) (hp : p ∈ sides S A) :
    Patch S (flip A p) d := h.2 _ hp

theorem Patch.drop (h : Patch S A (d+1)) : Patch S A d := by
  induction d generalizing A with
  | zero => exact h.good
  | succ _ ih => exact ⟨h.good,fun _ hp => ih (h.cross hp)⟩

theorem Patch.regular (h : Patch S A d) (hp : p ∈ sides S A)
    (hq : q ∈ sides S A) (hne : p ≠ q) : ∃ r, Regular S p q r :=
  Regular.third (sides_subset _ _ hp) (sides_subset _ _ hq) hne (h.good.2 p hp q hq hne)

theorem Tri.unique (h : Tri S A) (hp : p ∈ sides S A) (hq : q ∈ sides S A)
    (hne : p ≠ q) (hr : r ∈ sides S A) (hrp : r ≠ p) (hrq : r ≠ q)
    (hs : s ∈ sides S A) (hsp : s ≠ p) (hsq : s ≠ q) : r = s := by
  obtain ⟨t,_,_,_,ht⟩ := h.third hp hq hne
  have h₁ := ((ht _ hr).resolve_left hrp).resolve_left hrq
  have h₂ := ((ht _ hs).resolve_left hsp).resolve_left hsq
  exact h₁.trans h₂.symm

theorem Face.swap (h : Face S A p q r) : Face S A p r q :=
  ⟨h.tri,h.first,h.third,h.second,h.pr,h.pq,h.qr.symm⟩

theorem Face.cycle (h : Face S A p q r) : Face S A q r p :=
  ⟨h.tri,h.second,h.third,h.first,h.qr,h.pq.symm,h.pr.symm⟩

theorem Face.cases (h : Face S A p q r) (ht : t ∈ sides S A) :
    t = p ∨ t = q ∨ t = r := by
  by_cases he : t = p
  · exact Or.inl he
  by_cases he' : t = q
  · exact Or.inr (Or.inl he')
  exact Or.inr (Or.inr (h.tri.unique h.first h.second h.pq ht he he'
    h.third h.pr.symm h.qr.symm))

theorem Face.outside (h : Face S A p q r) (hs : Spans S) : r ∉ line p q := by
  intro hr
  have hv : On (sides S A) (cross p q) := by
    intro t ht
    rw [cross_zero]
    rcases h.cases ht with rfl | rfl | rfl
    · exact left_mem_line _ _
    · exact right_mem_line _ _
    · exact hr
  have hz := (defines_sides h.tri.1).on hv
  obtain ⟨a,ha,b,hb,c,hc,hab,hout⟩ := hs
  have he := line_unique ⟨p,q,h.pq,rfl⟩ (cross_zero.mp (hz a ha))
    (cross_zero.mp (hz b hb)) hab
  exact hout (he ▸ cross_zero.mp (hz c hc))

theorem Face.different (h : Face S A p q r) (hs : Spans S) (ha : Regular S p q s)
    (hb : Regular S p r t) : s ≠ t := by
  rintro rfl
  have he := line_unique (l := line p q) ⟨p,q,ha.pq,rfl⟩ (left_mem_line _ _)
    (show s ∈ line p q from ha.col) ha.pr
  exact h.outside hs (by rw [he]; exact hb.swap_last.col)

/-- Cross the wall p. The two new sides are determined by its two endpoints. -/
theorem Face.turn (h : Face S A p q r) (hs : Spans S)
    (ht : Tri S (flip A p)) (ha : Regular S p q s) (hb : Regular S p r t) :
    Face S (flip A p) p s t :=
  ⟨ht, flip_side h.first,h.tri.rotate h.first h.second ha,h.tri.rotate h.first h.third hb,
    ha.pr,hb.pr,h.different hs ha hb⟩

end Orchard.Dual

#print axioms Orchard.Dual.Face.outside
#print axioms Orchard.Dual.Face.turn
