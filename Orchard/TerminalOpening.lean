import Orchard.FollowingRow

/-!
# Opening credit for a general endpoint test

When every central pair is good, an obstruction to the first turn
exists. Only its effect on the two banks is needed. An endpoint test
with that property receives the same saving at the opening and the
last retained interval.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (gapCost)

variable {S A : Finset Point} {p x : Point} {l : Set Point} {K : DirectionTest}

def RejectsTurns (K : DirectionTest) (S : Finset Point) (p : Point) : Prop :=
  ∀ ⦃A l⦄, A ∈ chambers S → p ∈ sides S A → FailedTurn S A p l →
    ¬ K S A p l ∧ ¬ K S (flip (S \ A) p) p l

theorem rejects_following (hc : ¬ BrokenCenter S p) : RejectsTurns FollowingGate S p := by
  intro A l ha hp h
  have hp' := sides_subset _ _ hp
  have hm := antipode_side ha hp
  have h₁ : FollowingGate S A p l → FollowingTurn S A p l :=
    fun h => h.2.2 (ready_intact hc ha hp l)
  have h₂ : FollowingGate S (flip (S \ A) p) p l → FollowingTurn S (flip (S \ A) p) p l :=
    fun h => h.2.2 (ready_intact hc (flip_chamber hm) (flip_side hm) l)
  rcases h with h | h
  · refine ⟨fun ht => h (h₁ ht).1,fun ht => h ?_⟩
    have hn := (h₂ ht).2.1
    rw [flip_flip] at hn
    have := hn.antipode (antipode_chamber ha)
    rwa [double_antipode ha] at this
  · refine ⟨fun ht => h ?_,fun ht => h (h₂ ht).1⟩
    rw [antipode_flip A hp']
    exact (h₁ ht).2.1.antipode (flip_chamber hp)

theorem positive_for (hx : x ∈ sides S A) (hxp : x ≠ p)
    (h : ¬ K S A p (line p x)) : 1 ≤ directionLoad K S A p := by
  unfold directionLoad
  split
  · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨hxp,hx⟩,h⟩⟩
  · decide

theorem opening_for (ht : RejectsTurns K S p) (ha : A ∈ positiveSides S p) (hg : Good S A)
    (hx : x ∈ sides S A) (hxp : x ≠ p) (hn : ¬ Tri S (flip A x)) :
    2 ≤ directionLoad K S A p + directionLoad K S (flip (S \ A) p) p := by
  have hp := (mem_filter.mp (mem_filter.mp ha).1).2
  have hs := sides_subset _ _ hp
  obtain ⟨r,hr⟩ := RealRows.Regular.third hs (sides_subset _ _ hx) hxp.symm
    (hg.2 _ hp _ hx hxp.symm)
  have hf : FailedTurn S A p (line p x) := Or.inl fun h => hn (h x hx hxp (right_mem_line _ _))
  obtain ⟨h₁,h₂⟩ := ht hg.1.1 hp hf
  have hr' : r ∈ sides S (flip (S \ A) p) := by
    rw [antipode_flip A hs,antipode_sides (flip_chamber hp)]
    exact hg.1.rotate hp hx hr
  have he := line_unique (l := line p x) ⟨p,x,hxp.symm,rfl⟩ (left_mem_line _ _)
    (show r ∈ line p x from hr.col) hr.pr
  rw [he] at h₂
  exact Nat.add_le_add (positive_for hx hxp h₁) (positive_for hr' hr.pr.symm h₂)

namespace Sweep

variable (w : Sweep S p)

def terminalOK (K : DirectionTest) (i : ℕ) : Prop :=
  i+2 < w.m → K S (w.A i) p (w.L (i+1))

def terminalCost (K : DirectionTest) : ℕ := gapCost w.m (w.terminalOK K)

theorem terminalCost_le : w.terminalCost K ≤ w.rejections K := by
  unfold terminalCost rejections gapCost
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun he => hn (fun _ => he)⟩

theorem terminalCost_lt (hm : 2 ≤ w.m)
    (he : ¬ K S (w.A (w.m-2)) p (w.L (w.m-1))) :
    w.terminalCost K < w.rejections K := by
  unfold terminalCost rejections gapCost
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun h => hn (fun _ => h)⟩
  · intro h
    have hu := h (mem_filter.mpr ⟨mem_range.mpr (by omega : w.m-2 < w.m-1),by
      dsimp only
      rw [show w.m-2+1 = w.m-1 by omega]
      exact he⟩)
    exact (mem_filter.mp hu).2 (fun h => by omega)

theorem last_for (ht : RejectsTurns K S p) (hm : 2 ≤ w.m)
    (he : FailedTurn S (w.A (w.m-2)) p (w.L (w.m-1))) :
    w.terminalCost K + w.mirror.terminalCost K + 2 ≤
      w.rejections K + w.mirror.rejections K := by
  obtain ⟨ha,hp⟩ := w.wall (w.m-2) (by omega)
  obtain ⟨h₁,h₂⟩ := ht ha hp he
  have := w.terminalCost_lt hm h₁
  have := w.mirror.terminalCost_lt hm h₂
  omega

theorem first_for (ht : RejectsTurns K S p) (hm : 2 ≤ w.m) (he : FailedTurn S (w.A 0) p (w.L 0)) :
    w.reverse.terminalCost K + w.mirror.reverse.terminalCost K + 2 ≤
      w.reverse.rejections K + w.mirror.reverse.rejections K := by
  obtain ⟨ha,hp⟩ := w.wall 0 hm
  obtain ⟨h₁,h₂⟩ := ht ha hp he
  have h₃ := w.reverse.terminalCost_lt hm (by
    change ¬ K S (w.A (w.m-2-(w.m-2))) p (w.L (w.m-1-(w.m-1)))
    rw [Nat.sub_self,Nat.sub_self]
    exact h₁)
  have h₄ := w.mirror.reverse.terminalCost_lt hm (by
    change ¬ K S (w.mirror.A (w.m-2-(w.m-2))) p (w.L (w.m-1-(w.m-1)))
    rw [Nat.sub_self,Nat.sub_self]
    exact h₂)
  omega

end Sweep

theorem PencilChart.opening_terminal (d : PencilChart S p) (hturn : RejectsTurns K S p) (hs : Spans S)
    (ha : A ∈ positiveSides S p) (ho : d.EndSigns A) (hg : Good S A)
    (hx : x ∈ sides S A) (hxp : x ≠ p) (hn : ¬ Tri S (flip A x)) :
    d.sweep.terminalCost K + d.sweep.reverse.terminalCost K +
      (d.sweep.mirror.terminalCost K + d.sweep.mirror.reverse.terminalCost K) + 4 ≤
      ∑ B ∈ positiveSides S p, directionLoad K S B p := by
  have hm : 2 ≤ d.m := d.sweep.two hs d.hp
  have ht := d.four_open K hs ha ho
  have hp := opening_for hturn ha hg hx hxp hn
  obtain ⟨hl,hr⟩ := ho.neighbors hm
  rcases ho.endpoint hm ha hg hx hxp with hl'|hr'
  · have hf := d.sweep.failed_neighbor (i := 0) hm hl ha hg hx hxp hl'
      (d.determined (by omega)) hn
    have := d.sweep.first_for hturn hm hf
    have := d.sweep.terminalCost_le (K := K)
    have := d.sweep.mirror.terminalCost_le (K := K)
    omega
  · have hf := d.sweep.failed_neighbor (i := d.m-2) (show d.m-2+1 < d.m by omega)
      hr ha hg hx hxp hr' (d.determined (by omega)) hn
    have := d.sweep.last_for hturn hm hf
    have := d.sweep.reverse.terminalCost_le (K := K)
    have := d.sweep.mirror.reverse.terminalCost_le (K := K)
    omega

theorem best_terminal (hK : SymmetricTest K) (hturn : RejectsTurns K S p) (hs : Spans S) (hp : p ∈ S) (hc : ¬ BrokenCenter S p) :
    ∃ w : Sweep S p, 8*(w.terminalCost K+1) ≤ directionPrice K S p := by
  obtain ⟨A,ha,x,hx,hxp,hn⟩ := turn_obstruction hs hp hc
  obtain ⟨hm,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
  have hg : Good S A := by_contra fun h => hc ⟨A,hm,hp,h⟩
  obtain ⟨d,ho⟩ := PencilChart.open_at hm hp
  have ht := d.opening_terminal hturn hs ha ho hg hx hxp hn
  have hu : 2 * (∑ B ∈ positiveSides S p, directionLoad K S B p) ≤ directionPrice K S p :=
    positive_directions hK S p
  by_contra hh
  have hf (w : Sweep S p) : ¬ 8*(w.terminalCost K+1) ≤ directionPrice K S p :=
    fun h => hh ⟨w,h⟩
  have := hf d.sweep
  have := hf d.sweep.reverse
  have := hf d.sweep.mirror
  have := hf d.sweep.mirror.reverse
  omega

end Orchard.Dual

#print axioms Orchard.Dual.rejects_following
#print axioms Orchard.Dual.best_terminal
