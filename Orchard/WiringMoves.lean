import Orchard.WiringClock

/-!
# Adjacent reversals from a real sweep

The current order is a binary comparison on the original points.
A block occupies an interval when every outside point is either before
the entire block or after the entire block. A move reverses its
comparisons and leaves every other comparison unchanged. The target
order must already disagree on each reversed pair.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

structure Reversal {α : Type} [DecidableEq α] (T B : Finset α) (R R' goal : α → α → Prop) : Prop where
  subset : B ⊆ T
  interval : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ T \ B, R c a ↔ R c b
  decreasing : ∀ a ∈ B, ∀ b ∈ B, R a b ↔ goal b a
  update : ∀ a ∈ T, ∀ b ∈ T,
    R' a b ↔ if a ∈ B ∧ b ∈ B then R b a else R a b

inductive Sortable {α : Type} [DecidableEq α] (T : Finset α) (goal : α → α → Prop) :
    (α → α → Prop) → ℕ → ℕ → Prop where
  | done {R} (he : ∀ a ∈ T, ∀ b ∈ T, R a b ↔ goal a b) : Sortable T goal R 0 0
  | pair {B R R' i j} (hc : B.card = 2) (hr : Reversal T B R R' goal)
      (hs : Sortable T goal R' i j) : Sortable T goal R (i+1) j
  | triple {B R R' i j} (hc : B.card = 3) (hr : Reversal T B R R' goal)
      (hs : Sortable T goal R' i j) : Sortable T goal R i (j+1)

variable {S T : Finset Point} {X Y : Point → ℝ} {a b c : Point}
  {l : Set Point} {H : Finset (Set Point)} {t : ℝ} {time : Set Point → ℝ}

namespace Clock
variable (h : Clock S T X Y time)
include h

theorem event_time (ha : a ∈ T) (hb : b ∈ T) (he : Inv X Y a b) :
    gradient X Y a b = time (line a b) := by
  apply (gradient_iff he.xne).mpr
  exact ((h.level _ (h.inv_block ha hb he)
    _ (mem_pointsOn.mpr ⟨h.subset ha,left_mem_line _ _⟩) _ hb).mpr (right_mem_line _ _)).symm

theorem before_level (hH : H ⊆ blocks S T X Y)
    (hpast : ∀ k ∈ H, time k ≤ t)
    (hfuture : ∀ k ∈ blocks S T X Y, k ∉ H → t ≤ time k)
    (ht : t < 0) (ha : a ∈ T) (hb : b ∈ T) (hne : tilt X Y t a ≠ tilt X Y t b) :
    state H X Y a b ↔ tilt X Y t a < tilt X Y t b := by
  have hab : a ≠ b := fun e => hne (e ▸ rfl)
  have hm : line a b ∈ H ↔ Inv X (tilt X Y t) a b := by
    rw [tilt_lower]
    constructor
    · intro he
      have hinv := h.block_inv (hH he) (mem_pointsOn.mpr ⟨h.subset ha,left_mem_line _ _⟩)
        (mem_pointsOn.mpr ⟨h.subset hb,right_mem_line _ _⟩) hab
      refine ⟨hinv.xne,lt_of_le_of_ne ?_ (mt (gradient_iff hinv.xne).mp hne)⟩
      rw [h.event_time ha hb hinv]
      exact hpast _ he
    rintro ⟨hx,hg⟩
    have hi := inv_iff.mpr ⟨hx,hg.trans ht⟩
    rw [h.event_time ha hb hi] at hg
    by_contra hn
    exact hg.not_ge (hfuture _ (h.inv_block ha hb hi) hn)
  have hi : Inv X (tilt X Y t) a b ↔ Inv X (tilt X Y t) b a := ⟨Inv.symm,Inv.symm⟩
  rw [hi,before_xor,before_tilt] at hm
  have he : Before (tilt X Y t) X a b ↔ tilt X Y t a < tilt X Y t b := by simp [Before,hne]
  rw [he] at hm
  exact switch _ _ _ _ hm (h.before_neg ha hb hab)

theorem reverse_event (hH : H ⊆ blocks S T X Y) (hl : l ∈ blocks S T X Y) (hl' : l ∉ H)
    (hpast : ∀ k ∈ H, time k ≤ time l)
    (hfuture : ∀ k ∈ blocks S T X Y, k ∉ H → time l ≤ time k) :
    Reversal T (pointsOn S l) (state H X Y) (state (insert l H) X Y) (Before Y X) := by
  have hs := h.block_finite hl
  have hi := block_line hl
  refine ⟨hs,?_,?_,?_⟩
  · intro a ha b hb c hc
    obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
    have ha' := (h.level _ hl _ ha c hc)
    have hb' := (h.level _ hl _ hb c hc)
    have he : c ∉ l := fun e => hc' (mem_pointsOn.mpr ⟨h.subset hc,e⟩)
    rw [h.before_level hH hpast hfuture (h.time_neg _ hl) hc (hs ha) (mt ha'.mp he),
      h.before_level hH hpast hfuture (h.time_neg _ hl) hc (hs hb) (mt hb'.mp he),
      (h.level _ hl _ ha b (hs hb)).mpr (mem_pointsOn.mp hb).2]
  · intro a ha b hb
    by_cases he : a = b
    · subst b
      simp [state, Before]
    have he₁ := line_unique hi (mem_pointsOn.mp ha).2 (mem_pointsOn.mp hb).2 he
    have he₂ := line_unique hi (mem_pointsOn.mp hb).2 (mem_pointsOn.mp ha).2 (Ne.symm he)
    rw [← h.end_state (hs hb) (hs ha)]
    simp only [state,← he₁,← he₂,ite_eq_left hl,ite_eq_right hl']
  intro a ha b hb
  by_cases he : a = b
  · subst b
    simp [state,Before]
  have heq : a ∈ pointsOn S l ∧ b ∈ pointsOn S l ↔ line a b = l := by
    constructor
    · exact fun e => (line_unique hi (mem_pointsOn.mp e.1).2 (mem_pointsOn.mp e.2).2 he).symm
    rintro rfl
    exact ⟨mem_pointsOn.mpr ⟨h.subset ha,left_mem_line _ _⟩,
      mem_pointsOn.mpr ⟨h.subset hb,right_mem_line _ _⟩⟩
  simp only [heq]
  by_cases hm : line a b = l
  · have hm' : line b a = l := (KM.flipped_line he).trans hm
    simp [state,hm,hm',hl']
  simp [state,hm]

/-- Induct on the set of unprocessed lines, taking any earliest event
at every stage. Previously processed events may have the same slope. -/
theorem trace_aux (R : Finset (Set Point)) (hr : R ⊆ blocks S T X Y)
    (hcut : ∀ k ∈ blocks S T X Y \ R, ∀ l ∈ R, time k ≤ time l) :
    Sortable T (Before Y X) (state (blocks S T X Y \ R) X Y)
      (R.filter fun l => (pointsOn S l).card = 2).card
      (R.filter fun l => (pointsOn S l).card = 3).card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hn : R.Nonempty
    · obtain ⟨l,hl,hmin⟩ := R.exists_min_image time hn
      let H := blocks S T X Y \ R
      have hH : H ⊆ blocks S T X Y := sdiff_subset
      have hpre : ∀ k ∈ H, time k ≤ time l := fun k hk => hcut k hk l hl
      have hpost (k : Set Point) (hk : k ∈ blocks S T X Y) (hn : k ∉ H) : time l ≤ time k :=
        hmin k (Classical.byContradiction fun e => hn (mem_sdiff.mpr ⟨hk,e⟩))
      have hstep := h.reverse_event hH (hr hl) (fun e => (mem_sdiff.mp e).2 hl) hpre hpost
      have he : blocks S T X Y \ (R.erase l) = insert l H := by
        ext k
        simp only [H,mem_erase,mem_sdiff,mem_insert]
        by_cases e : k = l
        · subst k; simp [hr hl]
        simp [e]
      have htr := ih (R.erase l) (erase_ssubset hl) (Subset.trans (erase_subset _ _) hr)
        (by
          rw [he]
          intro k hk z hz
          have hzr := (mem_erase.mp hz).2
          rcases mem_insert.mp hk with rfl | hk
          · exact hmin z hzr
          exact hcut k hk z hzr)
      rw [he] at htr
      rcases block_cases (hr hl) with h₂ | h₃
      · have e₂ : l ∈ R.filter fun k => (pointsOn S k).card = 2 := mem_filter.mpr ⟨hl,h₂⟩
        have e₃ : l ∉ R.filter fun k => (pointsOn S k).card = 3 := by simp [h₂]
        have hdone := Sortable.pair h₂ hstep htr
        rw [filter_erase,filter_erase,card_erase_add_one e₂,erase_eq_of_notMem e₃] at hdone
        exact hdone
      have e₂ : l ∉ R.filter fun k => (pointsOn S k).card = 2 := by simp [h₃]
      have e₃ : l ∈ R.filter fun k => (pointsOn S k).card = 3 := mem_filter.mpr ⟨hl,h₃⟩
      have hdone := Sortable.triple h₃ hstep htr
      rw [filter_erase,filter_erase,card_erase_add_one e₃,erase_eq_of_notMem e₂] at hdone
      exact hdone
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty,filter_empty,filter_empty,card_empty]
    exact Sortable.done fun _ ha _ hb => h.end_state ha hb

end Clock

theorem ExactChart.sortable (h : ExactChart S T X Y) :
    Sortable T (Before Y X) (Before X Y)
      (crossings S T X Y 2).card (crossings S T X Y 3).card := by
  obtain ⟨time,hc⟩ := h.has_clock
  have hs := hc.trace_aux (blocks S T X Y) (Subset.refl _) (by simp)
  have he : state ⊥ X Y = Before X Y := by
    funext a b
    simp [state]
  have hf : (blocks S T X Y).filter (fun l => (pointsOn S l).card = 2) =
      crossings S T X Y 2 := by
    ext l
    rw [mem_filter,blocks,mem_union]
    constructor
    · rintro ⟨hl|hl,h₂⟩
      · exact hl
      have := (mem_tripleLines.mp (mem_filter.mp hl).1).2
      omega
    exact fun hl => ⟨.inl hl,(mem_ordinaryLines.mp (mem_filter.mp hl).1).2⟩
  have hg : (blocks S T X Y).filter (fun l => (pointsOn S l).card = 3) =
      crossings S T X Y 3 := by
    ext l
    rw [mem_filter,blocks,mem_union]
    constructor
    · rintro ⟨hl|hl,h₃⟩
      · have := (mem_ordinaryLines.mp (mem_filter.mp hl).1).2
        omega
      exact hl
    exact fun hl => ⟨.inr hl,(mem_tripleLines.mp (mem_filter.mp hl).1).2⟩
  rwa [sdiff_self,he,hf,hg] at hs

end Orchard.Wiring

#print axioms Orchard.Wiring.Clock.reverse_event
#print axioms Orchard.Wiring.ExactChart.sortable
