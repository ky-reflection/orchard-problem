import Orchard.WiringFlow

/-!
# A common set of marked ordinary lines

The parity calculation is synchronized with the geometric slope sweep.
Each negatively charged ordinary line is marked exactly once. The same
marks give the horizontal and vertical equations at every wire and
their cardinality is the odd-position count in the schedule.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

def totalFlow (S : Finset Point) (X : Point → ℝ) (L : Finset (Set Point)) (a : Point) :=
  ∑ l ∈ L, localFlow X (pointsOn S l) a

def net (S : Finset Point) (X : Point → ℝ) (L M : Finset (Set Point)) (a : Point) :=
  totalFlow S X L a - 2 * totalFlow S X M a

def mark (k : ℕ) (l : Set Point) (M : Finset (Set Point)) :=
  if k % 2 = 0 then insert l M else M

structure Marked (S T : Finset Point) (X Y : Point → ℝ)
    (A : Point → Point → Prop) (v : ℕ → Point) (L M : Finset (Set Point)) (t : ℕ) : Prop where
  subset : M ⊆ L
  schedule : Schedule T X Y v L.card t M.card
  first : ∀ a ∈ T, net S X L M a = parity T A a - parity T (Before Y X) a
  second : ∀ a ∈ T, net S Y L M a = parity T (Before Y X) a - parity T A a

variable {S T : Finset Point} {X Y : Point → ℝ}
  {A A' : Point → Point → Prop} {v : ℕ → Point} {L M : Finset (Set Point)}
  {l : Set Point} {k t : ℕ}

theorem net_insert (hl : l ∉ L) (hm : l ∉ M)
    (S : Finset Point) (X : Point → ℝ) (a : Point) (k : ℕ) :
    net S X (insert l L) (mark k l M) a =
      charge k * localFlow X (pointsOn S l) a + net S X L M a := by
  unfold net totalFlow mark charge
  rw [sum_insert hl]
  split
  · rw [sum_insert hm]
    ring
  ring

theorem Marked.prepend_pair (hv : Indexed T A v)
    (hr : Reversal T (pointsOn S l) A A' (Before Y X))
    (hc : Consecutive T (pointsOn S l) v k 2) (hm : Move T.card X Y v k 2) (hl : l ∉ L)
    (h : Marked S T X Y A' (fun i => v (mirror k 2 i)) L M t) :
    Marked S T X Y A v (insert l L) (mark k l M) t := by
  have hx : l ∉ M := fun e => hl (h.subset e)
  refine ⟨?_,?_,?_,?_⟩
  · unfold mark
    split
    · exact insert_subset_insert l h.subset
    exact Subset.trans h.subset (subset_insert _ _)
  · have he : (mark k l M).card = M.card + oddCost k := by
      unfold mark oddCost
      split <;> simp [hx]
    rw [he,card_insert_of_notMem hl]
    exact .pair hm h.schedule
  · intro a ha
    rw [net_insert hl hx,h.first a ha,← (hv.parity_pair ha hr hc hm).1]
    omega
  intro a ha
  rw [net_insert hl hx,h.second a ha,← (hv.parity_pair ha hr hc hm).2]
  omega

theorem Marked.prepend_triple (hv : Indexed T A v)
    (hr : Reversal T (pointsOn S l) A A' (Before Y X))
    (hc : Consecutive T (pointsOn S l) v k 3) (hm : Move T.card X Y v k 3)
    (h : Marked S T X Y A' (fun i => v (mirror k 3 i)) L M t) :
    Marked S T X Y A v L M (t+1) := by
  refine ⟨h.subset,.triple hm h.schedule,?_,?_⟩
  · intro a ha
    rw [h.first _ ha,hv.parity_triple ha hr hc]
  intro a ha
  rw [h.second _ ha,hv.parity_triple ha hr hc]

namespace Clock

variable {time : Set Point → ℝ} (h : Clock S T X Y time)
include h

theorem marked_aux (R : Finset (Set Point)) (hr : R ⊆ blocks S T X Y)
    (hcut : ∀ k ∈ blocks S T X Y \ R, ∀ l ∈ R, time k ≤ time l)
    (hv : Indexed T (state (blocks S T X Y \ R) X Y) v)
    (ha : Active T (state (blocks S T X Y \ R) X Y) X Y) :
    ∃ M, Marked S T X Y (state (blocks S T X Y \ R) X Y) v
      (R.filter fun l => (pointsOn S l).card = 2) M
      (R.filter fun l => (pointsOn S l).card = 3).card := by
  induction R using Finset.strongInductionOn generalizing v with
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
      have htr (w : ℕ → Point) := ih (R.erase l) (erase_ssubset hl) (v := w)
        (Subset.trans (erase_subset _ _) hr)
        (by
          rw [he]
          intro k hk z hz
          have hzr := (mem_erase.mp hz).2
          rcases mem_insert.mp hk with rfl | hk
          · exact hmin z hzr
          exact hcut k hk z hzr)
      rw [he] at htr
      rcases block_cases (hr hl) with h₂ | h₃
      · obtain ⟨k,hk⟩ := hv.consecutive hstep h₂ (by decide)
        obtain ⟨M,hM⟩ := htr _ (hv.next hstep hk) (ha.next hstep)
        have hn : l ∉ (R.erase l).filter fun z => (pointsOn S z).card = 2 := by simp
        have hf := hM.prepend_pair hv hstep hk (ha.move hstep hv hk) hn
        have e₂ : l ∈ R.filter fun z => (pointsOn S z).card = 2 := mem_filter.mpr ⟨hl,h₂⟩
        have e₃ : l ∉ R.filter fun z => (pointsOn S z).card = 3 := by simp [h₂]
        rw [filter_erase,filter_erase,insert_erase e₂,erase_eq_of_notMem e₃] at hf
        exact ⟨_,hf⟩
      obtain ⟨k,hk⟩ := hv.consecutive hstep h₃ (by decide)
      obtain ⟨M,hM⟩ := htr _ (hv.next hstep hk) (ha.next hstep)
      have hf := hM.prepend_triple hv hstep hk (ha.move hstep hv hk)
      have e₂ : l ∉ R.filter fun z => (pointsOn S z).card = 2 := by simp [h₃]
      have e₃ : l ∈ R.filter fun z => (pointsOn S z).card = 3 := mem_filter.mpr ⟨hl,h₃⟩
      rw [filter_erase,filter_erase,card_erase_add_one e₃,erase_eq_of_notMem e₂] at hf
      exact ⟨_,hf⟩
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at hv ⊢
    rw [filter_empty,filter_empty,card_empty]
    have hi : Indexed T (Before Y X) v := by
      refine ⟨hv.inside,hv.onto,?_⟩
      intro i hi j hj
      rw [← h.end_state (hv.inside _ hi) (hv.inside _ hj)]
      exact hv.order _ hi _ hj
    have hp (a : Point) (ha : a ∈ T) :
        parity T (state (blocks S T X Y) X Y) a = parity T (Before Y X) a := by
      have hf : T.filter (fun b => state (blocks S T X Y) X Y b a) =
          T.filter (fun b => Before Y X b a) :=
        filter_congr fun _ hb => h.end_state hb ha
      rw [parity,parity,hf]
    exact ⟨∅,Subset.refl _,.done hi,fun a ha => by simp [net,totalFlow,hp a ha],
      fun a ha => by simp [net,totalFlow,hp a ha]⟩

end Clock

theorem ExactChart.marked (h : ExactChart S T X Y) (hv : Indexed T (Before X Y) v) :
    ∃ M, Marked S T X Y (Before X Y) v
      (crossings S T X Y 2) M (crossings S T X Y 3).card := by
  obtain ⟨time,hc⟩ := h.has_clock
  have hs := hc.marked_aux (v := v) (blocks S T X Y) (Subset.refl _) (by simp)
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
  rw [sdiff_self,he,hf,hg] at hs
  exact hs hv (active_start T X Y)

end Orchard.Wiring

#print axioms Orchard.Wiring.Marked.prepend_pair
#print axioms Orchard.Wiring.ExactChart.marked
