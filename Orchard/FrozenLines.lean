import Orchard.NextRuns

/-!
# Frozen directions at a regular vertex

A direction on the pivot is frozen if neither of its wall rays can
carry a pair of good central chambers. At a triple intersection the
two chambers across the two sides of a triangular sector both touch
the remaining support. If both are damaged, that support is frozen.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A B : Finset Point} {p q x r : Point} {v : V}

def Frozen (S : Finset Point) (r : Point) (l : Set Point) : Prop :=
  ∀ A ∈ chambers S, r ∈ sides S A →
    (∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ l) →
      Good S A → Good S (flip A r) → False

def frozenLines (S : Finset Point) (r : Point) :=
  (tripleLines S).filter fun l => r ∈ l ∧ Frozen S r l

def frozenCount (S : Finset Point) := ∑ r ∈ S, (frozenLines S r).card

theorem same_bank (hr : Regular S p x r) (ha : A ∈ chambers S) (hb : B ∈ chambers S)
    (hra : r ∈ sides S A) (hrb : r ∈ sides S B)
    (hA : Weak S A v) (hB : Weak S B v) (hz : ∀ t : Point, val t v = 0 ↔ t ∈ line p x)
    (he : p ∈ A ↔ p ∈ B) (hg : Good S A) (hg' : Good S (flip A r)) : Good S B := by
  have hx := wall_sign ha hb hra hrb hr.p_mem hr.pr.symm he hr.q_mem hr.qr hr.swap_last.swap.col
  have hh (t : Point) (hne : t ≠ r) : t ∈ A ↔ t ∈ B := by
    by_cases ht : t ∈ S
    · by_cases hl : t ∈ line p x
      · rcases ((hr.mem_iff ht).mp hl) with rfl | rfl | h
        exacts [he,hx,(hne h).elim]
      have hn := mt (hz t).mp hl
      exact (hA.sign ht hn).trans (hB.sign ht hn).symm
    exact iff_of_false (fun h => ht ((mem_chambers.mp ha).1 h))
      (fun h => ht ((mem_chambers.mp hb).1 h))
  by_cases h : r ∈ A ↔ r ∈ B
  · have heq : A = B := by
      ext t
      rcases eq_or_ne t r with rfl|hne
      · exact h
      · exact hh t hne
    exact heq ▸ hg
  · have heq : flip A r = B := by
      ext t
      rcases eq_or_ne t r with rfl|hne
      · rw [mem_flip_self]
        tauto
      · rw [mem_flip hne]
        exact hh t hne
    exact heq ▸ hg'

theorem matching_ray (hv : Weak S A v)
    (hz : ∀ t : Point, val t v = 0 ↔ t ∈ line p x)
    (hpx : p ≠ x) (hq : q ∉ line p x) (h : Good S A) (h' : Good S (flip A r))
    (ha : r ∈ sides S A) {w : V}
    (hw : w = cross p x ∨ w = opposite (cross p x)) :
    ∃ C, Good S C ∧ Good S (flip C r) ∧ r ∈ sides S C ∧ Weak S C w := by
  have ht := oriented_ray hv ((hz p).mpr (left_mem_line _ _))
    ((hz x).mpr (right_mem_line _ _)) hpx (mt (hz q).mp hq)
  have ha' : Good S (flip (S \ A) r) := by
    rw [antipode_flip _ (sides_subset _ _ ha)]
    exact h'.antipode
  have hn := antipode_side h.1.1 ha
  rcases hw with rfl|rfl <;> rcases ht with hh|hh
  · exact ⟨A,h,h',ha,hh⟩
  · refine ⟨_,h.antipode,ha',hn,?_⟩
    have he : opposite (opposite (cross p x)) = cross p x := by
      simp [opposite,mix]
    exact he ▸ hh.antipode
  · exact ⟨_,h.antipode,ha',hn,hh.antipode⟩
  · exact ⟨A,h,h',ha,hh⟩

theorem frozen_of_turns (hs : Spans S) (hf : Face S A p x q) (hr : Regular S p x r)
    (hx : ¬ Good S (flip A x)) (hp : ¬ Good S (flip A p)) :
    Frozen S r (line p x) := by
  intro B _ hb hv hg hg'
  obtain ⟨v,hv,hz⟩ := hv
  obtain ⟨w,hw,hA,he⟩ : ∃ w, (w = cross p x ∨ w = opposite (cross p x)) ∧
      Weak S A w ∧ ∀ t : Point, val t w = 0 ↔ t ∈ line p x := by
    rcases hf.tri.vertex hf.first hf.second hf.pq with h | h
    · exact ⟨_,Or.inl rfl,h,fun _ => cross_zero⟩
    · exact ⟨_,Or.inr rfl,h,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  obtain ⟨C,hC,hC',hc,hcw⟩ := matching_ray hv hz hf.pq (hf.outside hs) hg hg' hb hw
  by_cases hpe : p ∈ C ↔ p ∈ A
  · exact hx (same_bank hr hC.1.1 (flip_chamber hf.second) hc
      (hf.tri.rotate hf.second hf.first hr.swap) hcw
      (hA.flip ((he x).mpr (right_mem_line _ _))) he
      (hpe.trans (mem_flip hf.pq).symm) hC hC')
  · apply hp
    apply same_bank hr hC.1.1 (flip_chamber hf.first) hc (hf.tri.rotate hf.first hf.second hr)
      hcw (hA.flip ((he p).mpr (left_mem_line _ _))) he _ hC hC'
    rw [mem_flip_self]
    tauto

theorem frozen_line (hs : Spans S) (hf : Face S A p x q) (hr : Regular S p x r)
    (hx : ¬ Good S (flip A x)) (hp : ¬ Good S (flip A p)) :
    line p x ∈ frozenLines S r :=
  mem_filter.mpr ⟨mem_tripleLines.mpr ⟨⟨p,x,hr.pq,rfl⟩,hr.card⟩,
    hr.col,frozen_of_turns hs hf hr hx hp⟩

end Orchard.Dual

#print axioms Orchard.Dual.same_bank
#print axioms Orchard.Dual.matching_ray
#print axioms Orchard.Dual.frozen_of_turns
#print axioms Orchard.Dual.frozen_line
