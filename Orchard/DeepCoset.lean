import Orchard.ArcCoset
import Orchard.QuarterDensity
import triples.orchard_deep_cut

/-!
# Actual finite subgroup witnesses for the deep cut

Keep the full number of completion failures and the actual defect
bound. For each proposed gap, a translation in the gap gives the
first alternative. Otherwise use an average row and its low-loss
coset. The energy counts, complement failures and cross defects all
come from that same coset.
-/

namespace Orchard

open Finset OrchardDeepCut

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A C : Finset G} {κ : G} {k : ℕ} {D : Finset (G × G)}
  {degree : G → ℤ} {w : OrchardFibre.Frame} {g M H : ℤ}

theorem exists_average_row (κ : G) (hA : 0 < A.card) :
    ∃ p ∈ A, ((missingRow κ A p).card : ℤ) ≤ (missingPairs κ A).card / (A.card : ℤ) := by
  by_contra! hn
  let n := (missingPairs κ A).card / A.card
  have h₁ : ((missingPairs κ A).card : ℤ) / (A.card : ℤ) = n := by
    exact (Int.natCast_ediv _ _).symm
  have h₂ := card_missingPairs_ge_rows (s := A) (κ := κ) (Subset.refl A)
    (n := n+1) (fun x hx => by have := hn x hx; omega)
  rw [mul_comm] at h₂
  have h₃ : n+1 ≤ n := (Nat.le_div_iff_mul_le hA).mpr h₂
  omega

theorem ArcBudget.deep_cross (h : ArcBudget w κ A k D degree) (hc : CompletionClosed κ C) :
    let i := ((A \ C).card : ℤ)
    2*i*((A.card:ℤ)-2*i-k) ≤ D.card := by
  let E := A \ C
  let U := A ∩ C
  have ht : (E.card : ℤ) * ((U.card : ℤ) - E.card) ≤ (missingRectangle κ A E U).card := by
    apply card_missingRectangle_ge
    intro x hx y hy hz
    refine mem_sdiff.mpr ⟨hz,fun hm => (mem_sdiff.mp hx).2 ?_⟩
    rw [add_comm] at hm
    exact (hc.mem_completion_iff (mem_inter.mp hy).2).mp hm
  have hd : Disjoint E U := by
    exact disjoint_left.mpr fun _ he hu => (mem_sdiff.mp he).2 (mem_inter.mp hu).2
  have hr := h.cross_rectangle sdiff_subset inter_subset_left hd
  rw [← h.exterior] at hr
  have hu : (A.card:ℤ) = E.card + (U.card:ℤ) := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (card_sdiff_add_card_inter A C).symm
  change 2*E.card*((A.card:ℤ)-2*E.card-k) ≤ D.card
  rw [hu]
  linarith only [ht,hr]

theorem ArcBudget.deep_witness (h : ArcBudget w κ A k D degree) (hd : (D.card : ℤ) ≤ g)
    (hrest : ∀ C, CompletionClosed κ C →
      Restored (A ∩ C).card ((k:ℤ)+(A \ C).card) (C \ A).card
        (missingPairs κ (A ∩ C)).card)
    (hM : 0 < M) (hH : 2*M < H) (hA : H ≤ A.card) :
    Witness A.card k (missingPairs κ A).card g M H := by
  by_cases hx : ∃ x : G, M < (lostBy A x).card ∧ ((lostBy A x).card:ℤ) < H
  · obtain ⟨x,hx,hx'⟩ := hx
    refine .inl ⟨_,hx,hx',?_,?_⟩
    · rw [mul_comm]
      exact translation_product_le_missingPairs κ A x
    rw [mul_comm]
    exact (h.smooth.translation_defect_le x).trans hd
  push Not at hx
  let b := M.toNat
  have hb : (b:ℤ) = M := Int.toNat_of_nonneg hM.le
  have hg : TranslationGap A b := by
    refine ⟨by omega,fun x h₂ => ?_⟩
    by_contra! hl
    have := hx x (by omega)
    omega
  obtain ⟨p,_,hp⟩ := exists_average_row κ (A := A) (by omega)
  let C := shortCoset A b p
  let d := ((missingPairs κ A).card:ℤ)
  let n := (H-d/A.card).toNat
  let i := ((A \ C).card:ℤ)
  have hu : ((A ∩ C).card:ℤ) = (A.card:ℤ)-i := by
    have := card_sdiff_add_card_inter A C
    unfold i
    omega
  have hn (x : G) (he : x ∈ A \ C) : n ≤ (missingRow κ A x).card := by
    have hl : b < (lostBy A (x-p)).card :=
      lt_of_not_ge fun h' => (mem_sdiff.mp he).2 ((mem_shortCoset hg.small).mpr h')
    have := hx (x-p) (by omega)
    have hh := card_lostBy_sub_le_rows κ A p x
    unfold n d
    omega
  refine .inr ⟨i,Int.natCast_nonneg _,?_,?_⟩
  · have hh := (h.smooth.row_charges sdiff_subset hn).1.trans hd
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    unfold n d
    omega
  intro hclose
  have hc : CompletionClosed κ C := by
    by_contra hbad
    have hl := (hg.subAddClosed p).missingPairs_ge_of_not_closed hbad A
    change ((A ∩ C).card:ℤ) * (((A ∩ C).card:ℤ)-i) ≤ d at hl
    rw [hu,show (A.card:ℤ)-i-i=(A.card:ℤ)-2*i by omega] at hl
    exact hclose.not_ge hl
  have h₁ := hc.missingPairs_ge_holes (B := A ∩ C) inter_subset_right
  rw [sdiff_inter_self_right] at h₁
  have he : Energy (A ∩ C).card (C \ A).card M (missingPairs κ (A ∩ C)).card := by
    rw [← hb]
    obtain ⟨ha,hl,hh⟩ := hg.energy_bounds hc
    exact ⟨ha,_,hl,hh⟩
  refine ⟨(h.deep_cross hc).trans hd,(C \ A).card,(missingPairs κ (A ∩ C)).card,
    Int.natCast_nonneg _,Int.natCast_nonneg _,?_⟩
  rw [← hu]
  exact ⟨h₁,he,hrest _ hc⟩

end Orchard

#print axioms Orchard.exists_average_row
#print axioms Orchard.ArcBudget.deep_cross
#print axioms Orchard.ArcBudget.deep_witness
