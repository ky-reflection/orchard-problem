import research.translation.PComplete
import research.translation.GPartition

/-! A second specification: only the count of exact three-point lines,
positive integer ceilings by their universal property, and chord/tangent
closure. Both specifications have unconditional proofs. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)

def Direct : Prop :=
  ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card →
    let D := S.card.choose 2 - 3 * (linesOfSize S 3).card
    D^10000 ≤ S.card^15001 →
    ∀ b : ℕ, 1 ≤ b → D ≤ b*S.card →
    ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
      (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧
      (S.image lift \ B.image Pt.rep).card + (B.image Pt.rep \ S.image lift).card ≤ 1254*b

theorem defect_exact (S : Finset Point) :
    S.card.choose 2 = 3 * (linesOfSize S 3).card + defects S := by
  have h := pair_equation S
  rw [Nat.choose_two_right]
  unfold triples tripleLines at h
  omega

theorem parent_iff (H : Finset Homogeneous) :
    Parent H ↔ ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
      (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧ H = B.image Pt.rep := by
  constructor
  · rintro ⟨C,o,B,hn,h,e⟩
    let _ := asGroup o (medial C)
    exact ⟨C,B,hn,fun p hp q hq => (completion o (medial C) p q) ▸ h p hp q hq,e⟩
  · rintro ⟨C,B,hn,h,e⟩
    obtain ⟨o,ho⟩ := hn
    let _ := asGroup o (medial C)
    refine ⟨C,o,B,⟨o,ho⟩,?_,e⟩
    intro p hp q hq
    rw [completion o (medial C)]
    exact h p hp q hq

private theorem difference (A B : Finset Homogeneous) :
    ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1

/-- No geometry hypotheses are required to identify the two targets. -/
theorem statement_iff_direct : Statement ↔ Direct := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N+1,?_⟩
    intro S hn
    dsimp only
    rw [defect_exact,Nat.add_sub_cancel_left]
    intro hd b hb he
    obtain ⟨H,hp,hc⟩ := h S (by omega) hd
    obtain ⟨C,B,hB,ht,rfl⟩ := (parent_iff H).mp hp
    rw [difference] at hc
    exact ⟨C,B,hB,ht,hc.trans (Nat.mul_le_mul_left _ ((ceiling (by omega) hb).mpr he))⟩
  · rintro ⟨N,h⟩
    refine ⟨N+1,?_⟩
    intro S hn hd
    have hs := h S (by omega)
    dsimp only at hs
    rw [defect_exact,Nat.add_sub_cancel_left] at hs
    have hb : 1 ≤ budget S := le_max_left _ _
    obtain ⟨C,B,hB,ht,he⟩ := hs hd (budget S) hb ((ceiling (by omega) hb).mp le_rfl)
    exact ⟨B.image Pt.rep,(parent_iff _).mpr ⟨C,B,hB,ht,rfl⟩,by rwa [difference]⟩

theorem direct_C : Direct := statement_iff_direct.mp theorem_C

#print axioms statement_iff_direct
#print axioms direct_C
#check pencil_goal
#check theorem_C
#check conditional_C
#check conditional_via_branches
#check conditional_three
#check conditional_two
#check grid_goal
#check conditional_one
end Orchard.RealRows.TheoremC
