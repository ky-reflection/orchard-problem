import Orchard.ArcRealPairs

/-!
# The angular budget for an actual labelled subset

The degree of a label is taken in the original configuration. The
parity charge on every point of the complement is removed before any
rounding on the retained rows.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration OrchardFibre

variable {S W : Finset Point} {p : Point} {w : Frame}

theorem frame_parity (hn : w.n = S.card) (hp : p ∈ S) :
    (defectDegree S p : ℤ) % 2 = w.ep := by
  have := degree_parity hp
  have := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
  unfold Frame.ep
  rw [hn]
  split <;> omega

theorem frame_complement (hn : w.n = S.card) (W : Finset Point) :
    w.ep * ((S \ W).card : ℤ) ≤ ∑ p ∈ S \ W, (defectDegree S p : ℤ) := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have := frame_parity hn (mem_sdiff.mp hp).1
  omega

theorem frame_degrees (hn : w.n = S.card) (hs : W ⊆ S) (hv : Violates S) :
    (∑ p ∈ W, (defectDegree S p : ℤ)) + w.ep * ((S \ W).card : ℤ) ≤
      2 * OrchardDeepCut.f w.n := by
  have ht := sum_sdiff hs (f := fun p => (defectDegree S p : ℤ))
  rw [← Nat.cast_sum (s := S), sum_defectDegree] at ht
  have hb : (defects S : ℤ) ≤ OrchardDeepCut.f w.n := by
    rw [hn]
    exact hv.budget
  have := frame_complement hn W
  omega

theorem frame_cut (hn : w.n = S.card) (hs : W ⊆ S) (hv : Violates S) :
    ((defectBlock S W W).card : ℤ) + 2 * cut S W ≤ 2 * OrchardDeepCut.f w.n ∧
    ((defectBlock S W W).card : ℤ) + w.ep * ((S \ W).card : ℤ) ≤ 2 * OrchardDeepCut.f w.n := by
  have ht := frame_degrees hn hs hv
  rw [← Nat.cast_sum, sum_degree_cut hs] at ht
  have hb : (defects S : ℤ) ≤ OrchardDeepCut.f w.n := by
    rw [hn]
    exact hv.budget
  have := defects_cut hs
  rw [card_defectBlock_self]
  omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {g : Point → G}

def actualDegree (S W : Finset Point) (g : Point → G) (x : G) : ℤ :=
  defectDegree S (pointOfLabel W g x)

namespace GroupModel

variable (h : GroupModel W κ g)
include h

theorem internal_row_le (hs : W ⊆ S) (hp : p ∈ W) :
    (defectRow (labelledDefects S W g) (g p)).card ≤ defectDegree S p := by
  have ht : defectRow (labelledDefects S W g) (g p) ⊆
      (defectNeighbors S p).image (fun q => (g p, g q)) := by
    intro a ha
    obtain ⟨hd,he⟩ := mem_filter.mp ha
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hd,hx,_⟩ := mem_defectBlock.mp hx
    have he' : x = p := h.inj hx hp he
    subst x
    exact mem_image.mpr ⟨y, (mem_defectNeighbors (hs hp)).mpr hd, rfl⟩
  exact (card_le_card ht).trans card_image_le

theorem arc_budget (hs : W ⊆ S) (hv : Violates S)
    (hn : w.n = S.card) (hm : w.m = W.card) :
    ArcBudget w κ (W.image g) (S \ W).card (labelledDefects S W g) (actualDegree S W g) := by
  have hk : ((S \ W).card : ℤ) = w.k := by
    rw [Frame.k, hn, hm, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  refine ⟨h.smooth_budget hs hv, by rw [h.card_labels, hm], hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [actualDegree, pointOfLabel_eq h hp]
    exact frame_parity hn (hs hp)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [actualDegree, pointOfLabel_eq h hp]
    exact Int.ofNat_le.mpr (h.internal_row_le hs hp)
  · rw [sum_image h.inj, Frame.G, ← hk, le_sub_iff_add_le]
    refine le_trans ?_ (frame_degrees hn hs hv)
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun p hp => by rw [actualDegree, pointOfLabel_eq h hp]
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact h.offFailures_row hs hp
  · have ht := (h.offFailures_twos hs).trans
      (twos_matching (V := S \ W) hs (fun _ he _ => he))
    rw [← hk, hm, show (W.card:ℤ)-W.card%2 = ↑(W.card-W.card%2) by omega, ← Nat.cast_mul]
    exact Int.ofNat_le.mpr ht

end GroupModel
end Orchard

#print axioms Orchard.frame_degrees
#print axioms Orchard.frame_cut
#print axioms Orchard.GroupModel.internal_row_le
#print axioms Orchard.GroupModel.arc_budget
