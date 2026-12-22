import Orchard.CrossNet

/-!
# One excess payment per support at a pivot

The argument works with overlapping sets in a list, including repeated
copies. Two strips in the same exceptional class can be paid in full
by two ordinary allowances if their entire support costs at most that.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

def InBudget (f : Point → ℕ) (C : ℕ) (w : Finset Point → ℕ)
    (F : Finset (Finset Point)) (d : Run) : Prop :=
  (∑ x ∈ d.partners, f x) ≤ C ∨ ∃ A ∈ F, d.partners ⊆ A ∧
    (∑ x ∈ d.partners, f x) ≤ C + w A ∧ (∑ x ∈ A, f x) ≤ 2*C

private theorem combine {A B T : Finset Point} (f : Point → ℕ)
    (h : T ⊆ A ∪ B) :
    (∑ x ∈ T, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset h).trans (Nat.le_add_right _ _)

private theorem occurs {x : Point} {L : List Run} :
    x ∈ System.union (L.map Run.partners) ↔ ∃ d ∈ L, x ∈ d.partners := by
  induction L with
  | nil => simp [System.union]
  | cons d L ih => simp [System.union,ih]

theorem family_budget (f : Point → ℕ) (C : ℕ) (w : Finset Point → ℕ)
    (F : Finset (Finset Point)) (L : List Run)
    (h : ∀ d ∈ L, InBudget f C w F d) :
    (∑ x ∈ System.union (L.map Run.partners), f x) ≤ L.length*C + ∑ A ∈ F, w A := by
  match L with
  | [] => simp [System.union]
  | d :: L =>
    have hc := combine (T := d.partners ∪ System.union (L.map Run.partners)) f
      (Subset.refl _)
    rw [List.map_cons,System.union,List.length_cons,add_mul,one_mul]
    have ht : ∀ e ∈ L, InBudget f C w F e :=
      fun e he => h e (List.mem_cons_of_mem d he)
    rcases h d List.mem_cons_self with hd|⟨A,hA,ha,hd,hu⟩
    · have ih := family_budget f C w F L ht
      omega
    by_cases he : ∃ e ∈ L, e.partners ⊆ A
    · obtain ⟨e,he,hs⟩ := he
      have ih := family_budget f C w F (L.erase e)
        (fun _ h' => ht _ (List.mem_of_mem_erase h'))
      have hl := List.length_erase_add_one he
      have H : d.partners ∪ System.union (L.map Run.partners) ⊆
          A ∪ System.union ((L.erase e).map Run.partners) := by
        intro x hx
        rcases mem_union.mp hx with h' | h'
        · exact mem_union_left _ (ha h')
        obtain ⟨g,hg,hx'⟩ := occurs.mp h'
        by_cases hge : g=e
        · subst g; exact mem_union_left _ (hs hx')
        exact mem_union_right _ (occurs.mpr ⟨g,(List.mem_erase_of_ne hge).mpr hg,hx'⟩)
      have := combine f H
      rw [← hl,add_mul,one_mul]
      omega
    have ih := family_budget f C w (F.erase A) L (by
      intro e h'
      rcases ht e h' with hh|⟨B,hB,hb,he',hb'⟩
      · exact Or.inl hh
      exact Or.inr ⟨B,mem_erase.mpr ⟨fun hba => he ⟨e,h',hba ▸ hb⟩,hB⟩,hb,he',hb'⟩)
    have := add_sum_erase F w hA
    omega
termination_by L.length
decreasing_by
  all_goals simp
  exact List.length_erase_le

end Orchard.RealRows

#print axioms Orchard.RealRows.family_budget
