import Orchard.WiringOrder

/-!
# Indexed wiring schedules

A schedule records how many pair reversals begin at positions
1, 3, 5, ... in one-based numbering. Positions in Lean are zero-based,
so this cost is charged at an even index. Both real coordinates vary
strictly and in opposite directions across each reversed interval.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T B : Finset α} {R R' : α → α → Prop} {v : ℕ → α}
  {X Y : α → ℝ} {i j k d n : ℕ}

def Active (T : Finset α) (R : α → α → Prop) (X Y : α → ℝ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, R a b → Before Y X b a → X a < X b ∧ Y b < Y a

theorem active_start (T : Finset α) (X Y : α → ℝ) :
    Active T (Before X Y) X Y := by
  intro a _ b _
  unfold Before
  grind

def oddCost (k : ℕ) := if k % 2 = 0 then 1 else 0

structure Move (n : ℕ) (X Y : α → ℝ) (v : ℕ → α) (k d : ℕ) : Prop where
  bound : k+d ≤ n
  reversed : ∀ i j, k ≤ i → i < j → j < k+d →
    X (v i) < X (v j) ∧ Y (v j) < Y (v i)

inductive Schedule (T : Finset α) (X Y : α → ℝ) : (ℕ → α) → ℕ → ℕ → ℕ → Prop where
  | done {v : ℕ → α} (h : Indexed T (Before Y X) v) : Schedule T X Y v 0 0 0
  | pair {v : ℕ → α} {k i j q : ℕ} (hm : Move T.card X Y v k 2)
      (hs : Schedule T X Y (fun a => v (mirror k 2 a)) i j q) :
      Schedule T X Y v (i+1) j (q+oddCost k)
  | triple {v : ℕ → α} {k i j q : ℕ} (hm : Move T.card X Y v k 3)
      (hs : Schedule T X Y (fun a => v (mirror k 3 a)) i j q) :
      Schedule T X Y v i (j+1) q

variable [DecidableEq α]

theorem Active.next (h : Active T R X Y) (hr : Reversal T B R R' (Before Y X)) :
    Active T R' X Y := by
  intro a ha b hb hab hba
  rw [hr.update _ ha _ hb] at hab
  split at hab
  · rename_i hm
    have := (hr.decreasing _ hm.2 _ hm.1).mp hab
    unfold Before at *
    grind
  exact h _ ha _ hb hab hba

theorem Active.move (h : Active T R X Y) (hr : Reversal T B R R' (Before Y X))
    (hv : Indexed T R v) (hc : Consecutive T B v k d) : Move T.card X Y v k d := by
  refine ⟨hc.bound,?_⟩
  intro i j hi hij hj
  have hi' : i < T.card := lt_of_lt_of_le (hij.trans hj) hc.bound
  have hj' : j < T.card := hj.trans_le hc.bound
  have ha := (hc.interval _ hi').mpr ⟨hi,hij.trans hj⟩
  have hb := (hc.interval _ hj').mpr ⟨hi.trans hij.le,hj⟩
  have he := (hv.order _ hi' _ hj').mpr hij
  exact h _ (hr.subset ha) _ (hr.subset hb) he ((hr.decreasing _ ha _ hb).mp he)

theorem Sortable.schedule (hs : Sortable T (Before Y X) R i j)
    (h : Active T R X Y) (hv : Indexed T R v) :
    ∃ q, Schedule T X Y v i j q := by
  induction hs generalizing v with
  | done he =>
    refine ⟨0,.done ⟨hv.inside,hv.onto,?_⟩⟩
    intro i hi j hj
    rw [← he _ (hv.inside _ hi) _ (hv.inside _ hj)]
    exact hv.order _ hi _ hj
  | pair hc hr _ ih =>
    obtain ⟨k,hk⟩ := hv.consecutive hr hc (by decide)
    obtain ⟨q,hq⟩ := ih (h.next hr) (hv.next hr hk)
    exact ⟨_,.pair (h.move hr hv hk) hq⟩
  | triple hc hr _ ih =>
    obtain ⟨k,hk⟩ := hv.consecutive hr hc (by decide)
    obtain ⟨q,hq⟩ := ih (h.next hr) (hv.next hr hk)
    exact ⟨_,.triple (h.move hr hv hk) hq⟩

theorem Run.schedule (hr : Run T X Y i j) (hv : Indexed T (Before X Y) v) :
    ∃ q, Schedule T X Y v ((needs T X Y).card / 2 + i) j q :=
  hr.moves.schedule (active_start T X Y) hv

end Orchard.Wiring

#print axioms Orchard.Wiring.Sortable.schedule
#print axioms Orchard.Wiring.Run.schedule
