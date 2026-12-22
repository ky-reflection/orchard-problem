import research.translation.ProjectionSync
import research.translation.VoteLocal

/-!
A single exceptional set for all long runs. The cut estimate uses only
the ten-point attachment rule and the real order budget.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Projection
open Gluing
open OrchardTail (Pivot)
open OrchardLosses (total)
variable {S : Finset Point} {p a : Point} {D d : Run}

-- A cut that rejects every direct attachment can contain only costly pivots.
theorem cut (c : ArrangementRuns S) (hs : Seed S p D) :
    let H := hull S (D.region p)
    S \ H ⊆ heavy c H.card := by
  intro H x hx
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  by_contra he
  have hsub : H ⊆ S := filter_subset _ _
  obtain ⟨V,hv,_,hi⟩ := contact c (terminal hs) hsub hx he
  exact ho (within hs hv hi)

theorem dichotomy (c : ArrangementRuns S) (hn : 1800 ≤ S.card)
    (hc : total c.system.pivots Pivot.charge + 288 ≤ 90 * (S.card : ℤ))
    (hs : Seed S p D) (hlarge : 108 ≤ (hull S (D.region p)).card) :
    (heavy c (hull S (D.region p)).card).card ≤ 107 := by
  let H := hull S (D.region p)
  let E := heavy c H.card
  have he := cost_cap c H.card
  have hb : (S \ H).card ≤ E.card := card_le_card (cut c hs)
  have heq := card_sdiff_of_subset (show H ⊆ S from filter_subset _ _)
  change 108 ≤ H.card at hlarge
  change E.card ≤ 107
  change 8 * (H.card : ℤ) * E.card ≤ _ at he
  have hsum : (S.card : ℤ) ≤ H.card + (E.card : ℤ) := by omega
  by_contra! h
  have hp := mul_nonneg (show (0:ℤ) ≤ H.card - 108 by omega)
    (show (0:ℤ) ≤ E.card - 108 by omega)
  have hn' : (1800:ℤ) ≤ S.card := by omega
  linarith only [hp,hsum,hn',hc,he]

theorem common_core (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ (D.region p).card = 13 ∧
      (S \ hull S (D.region p)).card ≤ 107 ∧
      ∃ c : ArrangementRuns S, (heavy c (hull S (D.region p)).card).card ≤ 107 := by
  obtain ⟨p,D,hs,hsize,_,hb,_⟩ := active_step (by omega : 500 ≤ S.card) hd
  obtain ⟨hsp,hl⟩ := Votes.initial (by omega : 500 ≤ S.card) hd
  obtain ⟨c,_,hc⟩ := Votes.real_budget hsp hl
  have hm : 108 ≤ (hull S (D.region p)).card := by
    have h := card_le_card (show Gluing.domain S (hull S (D.region p)) p D.u ⊆
        hull S (D.region p) from filter_subset _ _)
    omega
  have he := dichotomy c hn (by omega) hs hm
  exact ⟨p,D,hs,hsize,(card_le_card (cut c hs)).trans he,c,he⟩

-- The incoming run need not be traced, irreducible or known in advance.
theorem incoming (hs : Seed S p D) (ho : (S \ hull S (D.region p)).card ≤ 107)
    (hv : d.Valid S a) (hm : 57 ≤ d.m) :
    d.region a ⊆ hull S (D.region p) ∧ Seed S a d := by
  let H := hull S (D.region p)
  have ha : d.region a ⊆ S := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (mem_erase.mp (hv.path.subset hz)).2
    have h := hv.five
    simp only [Run.rows,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    exacts [(hv.central 0 (by omega)).p_mem,(hv.plus 0 (by omega)).p_mem,
      (hv.minus 0 (by omega)).p_mem]
  have hk : (d.region a \ H).card ≤ 107 :=
    (card_le_card (sdiff_subset_sdiff ha (Subset.refl _))).trans ho
  have hc := card_sdiff_add_card_inter (d.region a) H
  have hsz : (d.region a).card = 2*d.m+3 := by
    rw [Run.region,card_union_of_disjoint hv.row_disjoint,hv.card,hv.rows_card]
  rw [inter_comm,hsz] at hc
  have ht : 10 ≤ (H ∩ d.region a).card := by omega
  have hu := (terminal hs).patch hv ht
  have sub : d.region a ⊆ H := subset_union_right.trans (within hs hu)
  obtain ⟨C,_,hC⟩ := hs.cover (terminal hs)
  exact ⟨sub,hv,C,sub.trans hC⟩

theorem every_long_run (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card)
    (hv : d.Valid S a) (hm : 57 ≤ d.m) :
    Seed S a d ∧ ∀ i j, i+1 < d.m → j+1 < d.m →
      (disagree S (d.q i) (d.q (i+1)) (d.q j) (d.q (j+1))).card ≤ 535 := by
  obtain ⟨p,D,hs,_,ho,c,he⟩ := common_core hn hd
  obtain ⟨sub,h⟩ := incoming hs ho hv hm
  refine ⟨h,?_⟩
  intro i j hi hj
  have rel := ((h.first_step hi).symm.trans (h.first_step hj)).mono sub
  exact (pair_bound c hs (terminal hs) rel).trans (by omega)

-- Short runs cost linearly even without any algebraic support.
theorem every_run (hn : 1800 ≤ S.card) (hd : defects S ≤ S.card)
    (hv : d.Valid S a) : 16 * changes S d.q d.m ≤ 4050 * S.card := by
  by_cases hm : 57 ≤ d.m
  · obtain ⟨hs,_⟩ := every_long_run hn hd hv hm
    obtain ⟨hsp,hl⟩ := Votes.initial (by omega : 500 ≤ S.card) hd
    have := real_variation hs hsp hl
    omega
  have h : changes S d.q d.m ≤ (d.m-2) * S.card := by
    have he (i : ℕ) : (failures S d.q i).card ≤ S.card := card_le_card (filter_subset _ _)
    have := sum_le_sum (s := range (d.m-2)) fun i _ => he i
    rwa [sum_const,card_range,smul_eq_mul] at this
  have := Nat.mul_le_mul_right S.card (show d.m-2 ≤ 54 by omega)
  omega

#print axioms every_run
#print axioms common_core
#print axioms every_long_run
end Orchard.RealRows.Projection
