import Orchard.FamilyQuote

/-!
# Summing the support allowance at each pivot

A pivot on a high line omits the fixed part of each pair price.
Recover forty of those fixed parts from one strip or from its holes.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns

open OrchardPlane (Form)
open Orchard.Dual (Spans)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point} {d : Run}
    {q : Quote} {g : ℕ → ℕ → ℕ} {z D : ℕ} (c : ArrangementRuns S)

theorem clean_budget (hn : 2 ≤ S.card) (hw : c.Witnessed)
    (ha : FamilyQuote q g z D) (hg : ReturnBound S q g) (hl : maxLine S ≤ q.sides)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ q.population)
    (hp : p ∈ S) (he : p ∉ highPoints S) (hd : d ∈ c.runs p) :
    InBudget (c.entry q p) q.allowance (supplement z D) (atPoint S z p) d := by
  have h := c.valid p hp d hd
  obtain ⟨ho,ht⟩ := hw p hp d hd
  by_cases hm : d.m ≤ q.sides
  · left
    have := c.entry_clean_basic q he ha.lower h
    have := c.own_score q h ht hd
    have := c.reverse_bound q h
    have := ha.line d.m h.five hm
    omega
  obtain ⟨F,hf,hline⟩ : ∃ F, Supports p d.partners F ∧ F.noLine := by
    have hh := h.path
    have := h.card
    rcases hh.classify with ⟨F,hF,hL⟩|hL|⟨_,_,_,hhigh,_⟩|⟨_,_,_,l,hil,_,_,hit⟩
    · exact ⟨F,hF,hL⟩
    · have := hL.card_le hn (hh.subset.trans (erase_subset _ _))
      omega
    · exact (he hhigh).elim
    · have := hh.pair_bound (Subset.refl d.partners) l hit
      have := line_le_max hn hil
      omega
  exact c.support_charge ha hg (hb F hf.1 hline) he h ht ho hd hf hline (by omega)

theorem high_partner (he : p ∈ highPoints S) (x : Point) :
    c.entry q p x ≤ q.cap := by
  have := q.small (c.height x p)
  rw [entry,ite_eq_left he]
  omega

theorem high_budget (hn : 41 ≤ S.card) (hw : c.Witnessed)
    (ha : FamilyQuote q g z D) (hp : p ∈ S) (he : p ∈ highPoints S) :
    8 * (∑ x ∈ S.erase p, (c.entry q p x : ℤ)) +
      ((q.allowance:ℤ)-8*((q.price:ℤ)+q.cap)) * (defectDegree S p:ℤ) +
      320*(q.price:ℤ) ≤ (q.allowance:ℤ) * (c.system.pivot p).charge := by
  have hx : (∑ x ∈ c.system.holes p, c.entry q p x) ≤
      (c.system.holes p).card*q.cap := by
    have := sum_le_sum (s := c.system.holes p) (fun x _ => c.high_partner (q := q) he x)
    rwa [sum_const,smul_eq_mul] at this
  have hs : S.erase p ⊆ c.system.holes p ∪ System.union ((c.runs p).map Run.partners) := by
    intro x ht
    by_cases hm : x ∈ c.system.covered p
    · exact mem_union_right _ hm
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hm⟩)
  have ht := sum_le_sum_of_subset (f := c.entry q p) hs
  rw [← add_le_add_iff_right (∑ x ∈ c.system.holes p ∩
    System.union ((c.runs p).map Run.partners), c.entry q p x),sum_union_inter] at ht
  have hl : (∑ x ∈ S.erase p, c.entry q p x) + 40*q.price ≤
      (c.runs p).length*q.allowance + (c.system.holes p).card*(q.price+q.cap) := by
    rw [mul_add]
    cases hl : c.runs p with
    | nil =>
      have he' : c.system.holes p = S.erase p := by simp [System.holes,System.covered,
        system,hl,System.union]
      rw [he'] at hx ⊢
      have := Nat.mul_le_mul_right q.price (show 40 ≤ (S.erase p).card by
        have := card_erase_add_one hp; omega)
      omega
    | cons v L =>
      have hb (d : Run) (hd : d ∈ c.runs p) :
          (∑ x ∈ d.partners, c.entry q p x) + 40*q.price ≤ q.allowance := by
        have h := c.valid p hp d hd
        have hi (x : Point) (_ : x ∈ d.partners) :
            c.entry q p x + q.score (c.height p x) ≤ q.cap := by
          rw [entry,ite_eq_left he]
          have := q.small (c.height x p)
          have := q.small (c.height p x)
          omega
        have h₀ := sum_le_sum hi
        rw [sum_add_distrib,sum_const,smul_eq_mul,h.card] at h₀
        have := c.own_score q h (hw p hp d hd).2 hd
        have := ha.high _ h.five
        omega
      rw [hl] at hb ht
      have h₁ := hb v List.mem_cons_self
      have h₂ := run_sum_bound L (c.entry q p) q.allowance (fun d hd =>
        le_trans (Nat.le_add_right _ _) (hb d (List.mem_cons_of_mem _ hd)))
      have h₃ : (∑ x ∈ v.partners ∪ System.union (L.map Run.partners), c.entry q p x) ≤
          (∑ x ∈ v.partners, c.entry q p x) + ∑ x ∈ System.union (L.map Run.partners), c.entry q p x := by
        rw [← sum_union_inter]
        exact Nat.le_add_right _ _
      rw [List.map_cons,System.union] at ht
      rw [List.length_cons,add_mul,one_mul]
      omega
  have hi := Int.ofNat_le.mpr hl
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi
  have hd := c.degree_le_holes hp
  rw [System.holes_card] at hd
  have hd' := Int.mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (q.allowance:ℤ)-8*((q.price:ℤ)+q.cap) by have := ha.holes; omega)
  rw [Pivot.charge,System.holes_card,System.count]
  simp only [system,List.length_map] at *
  linarith only [hi,hd']

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.clean_budget
#print axioms Orchard.RealRows.ArrangementRuns.high_budget
