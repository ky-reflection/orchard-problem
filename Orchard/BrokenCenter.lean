import Orchard.OpeningChart
import Orchard.CreditRuns

/-!
# Opening the sweep at an already damaged sector

A central failure costs two directions in each positive chamber
at the opening, and repeats in the antipodal lift. Choosing this
opening saves all eight units for the initial interval.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System ArrangementRuns gapCost partition_credit)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p : Point} {K : DirectionTest}

def BrokenCenter (S : Finset Point) (p : Point) : Prop :=
  ∃ B ∈ chambers S, p ∈ sides S B ∧ ¬ Good S B

theorem Spans.other_point (hs : Spans S) (hp : p ∈ S) : (S.erase p).Nonempty := by
  have := hs.two
  apply card_pos.mp
  rw [card_erase_of_mem hp]
  omega

theorem Sweep.two (w : Sweep S p) (hs : Spans S) (hp : p ∈ S) : 2 ≤ w.m := by
  by_contra hn
  obtain ⟨q,hq⟩ := hs.other_point hp
  obtain ⟨i,hi,_⟩ := w.cover q hq
  obtain ⟨hl,hlp⟩ := w.line i hi
  have hh (r : Point) (hr : r ∈ S) : r ∈ w.L i := by
    by_cases he : r = p
    · exact he.symm ▸ hlp
    obtain ⟨j,hj,hj'⟩ := w.cover r (mem_erase.mpr ⟨he,hr⟩)
    rw [show i = j by omega,← hj']
    exact right_mem_line _ _
  obtain ⟨a,ha,b,hb,r,hr,hab,hout⟩ := hs
  exact hout (line_unique (mem_lines.mp hl).1 (hh a ha) (hh b hb) hab ▸ hh r hr)

theorem broken_center_of_defect (hs : Spans S) (hp : p ∈ S)
    (hd : 0 < defectDegree S p) : BrokenCenter S p := by
  obtain ⟨q,hq⟩ := card_pos.mp hd
  obtain ⟨_,hqs,hne,hn⟩ := mem_defectPairs.mp ((mem_defectNeighbors hp).mp hq)
  obtain ⟨w⟩ := sweep_exists hp
  obtain ⟨i,hi,he⟩ := w.cover q (mem_erase.mpr ⟨hne.symm,hqs⟩)
  by_contra hh
  have hg (j : ℕ) (_ : 0 ≤ j) (hj : j+1 < w.m) : Patch S (w.A j) 0 :=
    show Good S (w.A j) from by_contra fun h => hh ⟨_,(w.wall j hj).1,(w.wall j hj).2,h⟩
  obtain ⟨x,y,hr,hx,_⟩ := w.name (w.two hs hp) le_rfl hg (Nat.zero_le i) hi
  exact hn (by change (pointsOn S (line p q)).card = 3; rw [he,← hx,hr.card])

theorem BrokenCenter.positive (h : BrokenCenter S p) :
    ∃ B ∈ positiveSides S p, ¬ Good S B := by
  obtain ⟨B,hB,hp,hn⟩ := h
  by_cases hm : p ∈ B
  · exact ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨hB,hp⟩,hm⟩,hn⟩
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨antipode_chamber hB,antipode_side hB hp⟩,
    mem_sdiff.mpr ⟨sides_subset _ _ hp,hm⟩⟩,fun hg => hn ((good_antipode hB).mp hg)⟩

theorem twin_positive (ha : A ∈ positiveSides S p) :
    flip (S \ A) p ∈ positiveSides S p := by
  obtain ⟨ha,hm⟩ := mem_filter.mp ha
  obtain ⟨hc,hp⟩ := mem_filter.mp ha
  have hs := antipode_side hc hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip_chamber hs,flip_side hs⟩,
    mem_flip_self.mpr fun he => (mem_sdiff.mp he).2 hm⟩

theorem twin_ne (hs : Spans S) (hp : p ∈ S) (A : Finset Point) : A ≠ flip (S \ A) p := by
  intro he
  obtain ⟨q,hq⟩ := hs.other_point hp
  have hm : q ∈ A ↔ q ∈ flip (S \ A) p := by rw [← he]
  rw [mem_flip (mem_erase.mp hq).1,mem_sdiff,and_iff_right (mem_erase.mp hq).2] at hm
  have hn : q ∉ A := fun h => hm.mp h h
  exact hn (hm.mpr hn)

theorem PencilChart.four_open (d : PencilChart S p) (K : DirectionTest) (hs : Spans S)
    (ha : A ∈ positiveSides S p) (ho : d.EndSigns A) :
    d.sweep.rejections K + d.sweep.reverse.rejections K +
      (d.sweep.mirror.rejections K + d.sweep.mirror.reverse.rejections K) +
      (directionLoad K S A p + directionLoad K S (flip (S \ A) p) p) ≤
      ∑ B ∈ positiveSides S p, directionLoad K S B p := by
  let T : Finset (Finset Point) := {A,flip (S \ A) p}
  have hT : T ⊆ positiveSides S p := by
    intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact ha
    · exact (mem_singleton.mp hB).symm ▸ twin_positive ha
  have he : (∑ B ∈ T, directionLoad K S B p) =
      directionLoad K S A p + directionLoad K S (flip (S \ A) p) p := by
    rw [show T = {A,flip (S \ A) p} from rfl,sum_insert (by simpa using twin_ne hs d.hp A),sum_singleton]
  rw [← he]
  apply d.sweep.four_directions_spare K hT
  · intro i hi h
    rcases mem_insert.mp h with h | h
    · exact ho.missed hi h
    · exact ho.opposite.missed hi (mem_singleton.mp h)
  · intro i hi h
    rcases mem_insert.mp h with h | h
    · exact ho.missed_mirror hi h
    · exact ho.opposite.missed_mirror hi (mem_singleton.mp h)

theorem best_broken (hK : SymmetricTest K) (hs : Spans S) (hc : BrokenCenter S p) :
    ∃ w : Sweep S p, 8*(w.rejections K+1) ≤ directionPrice K S p := by
  obtain ⟨A,ha,hn⟩ := hc.positive
  obtain ⟨hm,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨d,ho⟩ := PencilChart.open_at hm hp
  have h₁ : directionLoad K S A p = 2 := ite_eq_right (fun h => hn h.1)
  have h₂ : directionLoad K S (flip (S \ A) p) p = 2 := by
    rw [directionLoad,flip_flip,good_antipode hm]
    exact ite_eq_right (fun h => hn h.2)
  have ht := d.four_open K hs ha ho
  rw [h₁,h₂] at ht
  have hu : 2 * (∑ B ∈ positiveSides S p, directionLoad K S B p) ≤ directionPrice K S p :=
    positive_directions hK S p
  by_contra hn
  have hf (w : Sweep S p) : ¬ 8*(w.rejections K+1) ≤ directionPrice K S p :=
    fun h => hn ⟨w,h⟩
  have := hf d.sweep
  have := hf d.sweep.reverse
  have := hf d.sweep.mirror
  have := hf d.sweep.mirror.reverse
  omega

theorem broken_runs (hK : SymmetricTest K) (hs : Spans S) (hc : BrokenCenter S p)
    (hg : ∀ ⦃A p l⦄, K S A p l → Good S A) (hr : TestRetains S K) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        directionPrice K S p + defectDegree S p := by
  obtain ⟨w,hw⟩ := best_broken hK hs hc
  have hf := w.isolated_fits (E := fun i => K S (w.A i) p (w.L (i+1))) hp fun _ _ h => hg h
  obtain ⟨L,hL,hl⟩ := partition_credit hp hf w.all_blocks (hr hp w)
  rw [w.isolated_sum hp] at hl
  unfold Sweep.rejections at hw
  exact ⟨L,hL,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.two
#print axioms Orchard.Dual.broken_center_of_defect
#print axioms Orchard.Dual.PencilChart.four_open
#print axioms Orchard.Dual.best_broken
#print axioms Orchard.Dual.broken_runs
