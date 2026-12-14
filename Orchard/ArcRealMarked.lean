import Orchard.ArcRealCut
import Orchard.Restore

/-!
# The finite frame data from actual incidences

The only geometric input beyond the labelled subset is a grid
certificate for the exact triples with two retained points. Each
of the three numerical cut inequalities is proved for that same
subset. A lone smooth outlier is charged against the cut.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.GroupModel

open Restoration OrchardFibre

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S W : Finset Point} {w : Frame} {κ : G} {g : Point → G} {C : Finset G}

variable (h : GroupModel W κ g)
include h

theorem retained_matching (hs : W ⊆ S) (hc : CompletionClosed κ C) :
    let B := retained W g C
    2 * (twos S B).card ≤ (S \ W).card * (B.card - B.card % 2) := by
  intro B
  apply twos_matching ((retained_subset W g C).trans hs)
  intro E he hm
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, fun hw => ?_⟩
  have ht := h.outlier_lines hc (E := E) (mem_sdiff.mpr ⟨hw, (mem_sdiff.mp he).2⟩)
  exact hm.ne_empty ht

/-- At a lone smooth outlier any exact line to a retained point must
use one of the unlabelled originals as its third point. -/
theorem single_cut (hs : W ⊆ S) (hc : CompletionClosed κ C)
    (ho : (W \ retained W g C).card = 1) :
    (retained W g C).card ≤ cut S (retained W g C) + (S \ W).card := by
  let B := retained W g C
  have hb : B ⊆ W := retained_subset W g C
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (W \ B).card from ho.symm ▸ Nat.one_pos)
  obtain ⟨hpw,hpo⟩ := mem_sdiff.mp hp
  have hp' : p ∈ S \ B := mem_sdiff.mpr ⟨hs hpw, hpo⟩
  have ht : B ⊆ (defectBlock S B (S \ B)).image Prod.fst ∪
      (S \ W).image (remaining S p) := by
    intro q hq
    have hpq : p ≠ q := fun e => hpo (e.symm ▸ hq)
    by_cases hl : line p q ∈ tripleLines S
    · obtain ⟨E,he,hep,heq,hel,hsz⟩ := third_point (hs hpw) (hs (hb hq)) hpq hl
      have hout : E ∉ W := by
        intro hew
        have hnot : E ∉ B := by
          intro heB
          have hcomp := (h.rule hpw (hb hq) hew hpq hep heq).mp hel
          rw [add_comm (g p)] at hcomp
          have hmem := (hc.mem_completion_iff (mem_filter.mp hq).2).mp
            (hcomp.symm ▸ (mem_filter.mp heB).2)
          exact hpo (mem_filter.mpr ⟨hpw,hmem⟩)
        exact hep (card_le_one.mp ho.le E (mem_sdiff.mpr ⟨hew,hnot⟩) p hp)
      have hline := line_unique (mem_tripleLines.mp hl).1 (left_mem_line _ _) hel hep.symm
      refine mem_union.mpr (.inr (mem_image.mpr ⟨E,mem_sdiff.mpr ⟨he,hout⟩,?_⟩))
      apply remaining_eq hpq.symm heq.symm
      rw [← hline, hsz]
      ext x
      simp only [mem_insert, mem_singleton, or_comm (a := x = q) (b := x = E)]
    have hd : (p,q) ∈ defectPairs S :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs hpw, hs (hb hq), hpq⟩,hl⟩
    exact mem_union.mpr (.inl (mem_image.mpr
      ⟨(q,p),mem_defectBlock.mpr ⟨defectPairs_symm hd,hq,hp'⟩,rfl⟩))
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem frame_marked (hs : W ⊆ S) (hv : Violates S) (hn : w.n = S.card) (hm : w.m = W.card)
    (hc : CompletionClosed κ C) (ho : (W.image g \ C).card ≤ 1)
    (hp : w.Projection C.card (twos S (retained W g C)).card) :
    w.Marked (W.image g \ C).card C.card (2 * (twos S (retained W g C)).card)
      (missingPairs κ (W.image g ∩ C)).card := by
  let B := retained W g C
  let y : ℤ := (W.image g \ C).card
  have hb : B ⊆ W := retained_subset W g C
  have hb' := hb.trans hs
  have hy : ((W \ B).card : ℤ) = y := congrArg Nat.cast (h.card_outliers C)
  have hk : ((S \ W).card : ℤ) = w.k := by
    rw [Frame.k, hn, hm, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  have hu : (B.card : ℤ) = w.m-y := by
    have := card_sdiff_add_card_eq_card hb
    omega
  have hl : ((S \ B).card : ℤ) = w.k+y := by
    have := card_sdiff_add_card_eq_card hb'
    have := card_sdiff_add_card_eq_card hs
    omega
  refine ⟨⟨by omega, by omega⟩, ?_, ⟨_,rfl,hp⟩, ?_⟩
  · have ht := Int.ofNat_le.mpr (h.retained_matching hs hc)
    change ((2 * (twos S B).card : ℕ) : ℤ) ≤ (↑((S \ W).card * (B.card - B.card%2)) : ℤ) at ht
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, hk, Nat.cast_sub (Nat.mod_le _ _),
      Int.natCast_mod, Nat.cast_ofNat, hu] at ht
    exact ht
  · obtain ⟨h₁,h₂⟩ := frame_cut hn hb' hv
    rw [hl] at h₂
    refine ⟨cut S B, (defectBlock S B B).card, by omega, h₁, h₂, ?_, ?_, ?_⟩
    · change y*(w.m-2*y-w.k) ≤ _
      rcases (show y = 0 ∨ y = 1 by unfold y; omega) with he | he
      · rw [he, zero_mul]; omega
      · have hh : (W \ B).card = 1 := by omega
        have hcut : B.card ≤ cut S B + (S \ W).card := h.single_cut hs hc hh
        rw [he, one_mul]
        omega
    · have he := Int.ofNat_le.mpr (cross_pairs_upper hb')
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        cast_pairs, hu, hl] at he
      exact he
    · have he := Int.ofNat_le.mpr ((h.restrict hb).core_failures hb')
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hu] at he
      change ((missingPairs κ ((retained W g C).image g)).card : ℤ) ≤ _ at he
      rw [image_retained] at he
      exact he

end Orchard.GroupModel

#print axioms Orchard.GroupModel.retained_matching
#print axioms Orchard.GroupModel.single_cut
#print axioms Orchard.GroupModel.frame_marked
