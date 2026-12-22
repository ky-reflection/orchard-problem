import research.translation.VoteClosure
import research.translation.VoteExistence

/-!
A local dichotomy for projection errors. A low-cost centre has a single
strip meeting a prescribed set in ten points. No global support set or
terminal closure enters the incidence estimate.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Projection
open Gluing
open OrchardTail (Pivot)
open OrchardLosses (total)
variable {S A U V : Finset Point} {p x : Point} {D : Run}

def cost (c : ArrangementRuns S) (x : Point) := (c.system.pivot x).charge

def heavy (c : ArrangementRuns S) (m : ℕ) :=
  S.filter fun x => 8 * (m : ℤ) ≤ 9 * cost c x

theorem cost_cap (c : ArrangementRuns S) (m : ℕ) :
    8 * (m : ℤ) * (heavy c m).card ≤ 9 * total c.system.pivots Pivot.charge := by
  have h : ∑ _x ∈ heavy c m, 8 * (m : ℤ) ≤ ∑ x ∈ heavy c m, 9 * cost c x :=
    sum_le_sum fun _ hx => (mem_filter.mp hx).2
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm ((heavy c m).card : ℤ)] at h
  exact h.trans (Int.mul_le_mul_of_nonneg_left
    (c.system.subset_charge (A := heavy c m) (filter_subset _ _)) (by decide))

-- Only the covering property of the ordered runs is used here.
theorem hit (c : ArrangementRuns S) (ha : A ⊆ S) (hx : x ∈ S) (ho : x ∉ A)
    (hc : x ∉ heavy c A.card) :
    ∃ d ∈ c.runs x, 10 ≤ (A ∩ d.partners).card := by
  by_contra! hn
  have hsub : A ⊆ S.erase x := by
    intro q hq
    exact mem_erase.mpr ⟨fun e => ho (e ▸ hq),ha hq⟩
  have ht := OrchardLosses.total_le (c.system.strips x)
    (f := fun T => ((A ∩ T).card : ℤ)) (g := fun _ => 9) (by
      intro T hT
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hT
      have := hn d hd
      omega)
  rw [OrchardLosses.total_const] at ht
  have he := c.system.charge_subset hsub
  have hb := (c.system.pivot x).holes_nn
  apply hc
  refine mem_filter.mpr ⟨hx,?_⟩
  unfold cost Pivot.charge
  rw [System.count]
  omega

-- A single direct attachment to U suffices. No iteration is required.
theorem contact (c : ArrangementRuns S) (hu : Grown S A U) (hs : U ⊆ S)
    (hx : x ∈ S) (hc : x ∉ heavy c U.card) :
    ∃ V, Grown S A V ∧ U ⊆ V ∧ x ∈ V := by
  by_cases ho : x ∈ U
  · exact ⟨U,hu,Subset.refl _,ho⟩
  obtain ⟨d,hd,hn⟩ := hit c hs hx ho hc
  have ht : 10 ≤ (U ∩ d.region x).card :=
    hn.trans (card_le_card (inter_subset_inter (Subset.refl _) subset_union_left))
  exact ⟨_,hu.patch (c.valid x hx d hd) ht,subset_union_left,
    mem_union_right _ (mem_union_right _ (by simp [Run.rows]))⟩

-- The contacts of a finite test can be replayed together.
theorem gather (c : ArrangementRuns S) (hu : Grown S A U) (hs : U ⊆ S)
    (V : Finset Point) (hv : ∀ x ∈ V, x ∈ S ∧ x ∉ heavy c U.card) :
    ∃ W, Grown S A W ∧ U ⊆ W ∧ V ⊆ W := by
  induction V using Finset.induction_on with
  | empty => exact ⟨_,hu,Subset.refl _,empty_subset _⟩
  | @insert x V _ ih =>
    obtain ⟨hx,hc⟩ := hv x (mem_insert_self _ _)
    obtain ⟨W,hw,hi,he⟩ := contact c hu hs hx hc
    obtain ⟨Z,hz,_,hZ⟩ := ih (fun y hy => hv y (mem_insert_of_mem hy))
    exact ⟨_,hw.merge hz,hi.trans subset_union_left,
      insert_subset (mem_union_left _ he) (hZ.trans subset_union_right)⟩

#print axioms cost_cap
#print axioms hit
#print axioms gather
end Orchard.RealRows.Projection
