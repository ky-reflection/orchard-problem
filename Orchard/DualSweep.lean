import Orchard.SweepOrder

/-!
# The chambers traversed by a real sweep

The mask at the midpoint of a gap gives its wall cell. Adding the
pivot chooses the positive incident chamber. Signs at both endpoints
are weak, and every original in a crossing changes sign at once.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S : Finset Point} {p q : Point} {i j : ℕ}

namespace PencilChart

variable (d : PencilChart S p)

def mid (i : ℕ) := (d.atIndex i + d.atIndex (i+1)) / 2

def A (i : ℕ) := insert p (mask (S.erase p) (d.vec (d.mid i)))

theorem mem_A (hq : q ∈ S.erase p) (i : ℕ) :
    q ∈ d.A i ↔ 0 < val q (d.vec (d.mid i)) := by
  simp only [A,mem_insert,mask,mem_filter,hq,(mem_erase.mp hq).1,true_and,false_or]

theorem mid_between (hi : i+1 < d.m) : d.atIndex i < d.mid i ∧ d.mid i < d.atIndex (i+1) := by
  have h := d.strict (i := i) (by omega) hi (by omega)
  unfold mid
  constructor <;> linarith only [h]

theorem earlier (hi : i+1 < d.m) (hj : j < d.m) (he : j ≤ i) :
    d.atIndex j < d.mid i :=
  lt_of_le_of_lt (d.mono hj (by omega) he) (d.mid_between hi).1

theorem later (hi : i+1 < d.m) (hj : j < d.m) (he : i < j) :
    d.mid i < d.atIndex j :=
  lt_of_lt_of_le (d.mid_between hi).2 (d.mono hi hj he)

theorem strict_mid (hi : i+1 < d.m) :
    Strict (S.erase p) (mask (S.erase p) (d.vec (d.mid i))) (d.vec (d.mid i)) := by
  apply strict_mask
  intro q hq
  obtain ⟨j,hj,he⟩ := d.index hq
  rw [ne_eq,d.zero hq,← he]
  rcases le_or_gt j i with h | h
  · exact (d.earlier hi hj h).ne'
  · exact (d.later hi hj h).ne

theorem wall (hi : i+1 < d.m) : d.A i ∈ chambers S ∧ p ∈ sides S (d.A i) := by
  have hw : mask (S.erase p) (d.vec (d.mid i)) ∈ walls S p :=
    mem_cells.mpr ⟨filter_subset _ _,_,on_singleton.mpr (d.val_pivot _),d.strict_mid hi⟩
  obtain ⟨_,hc,hp⟩ := wall_chambers d.hp hw
  exact ⟨hc,mem_filter.mpr ⟨d.hp,by rw [A,erase_insert hp]; exact hw⟩⟩

theorem positive_after (hi : i+1 < d.m) (hj : j < d.m) (hq : q ∈ S.erase p)
    (he : d.atIndex j = d.root q) (h : j ≤ i) : q ∈ d.A i ↔ 0 < rate p q d.c := by
  rw [d.mem_A hq,d.eval hq,← he,mul_pos_iff_of_pos_right (sub_pos.mpr (d.earlier hi hj h))]

theorem positive_before (hi : i+1 < d.m) (hj : j < d.m) (hq : q ∈ S.erase p)
    (he : d.atIndex j = d.root q) (h : i < j) : q ∈ d.A i ↔ rate p q d.c < 0 := by
  have hn := sub_neg.mpr (d.later hi hj h)
  rw [d.mem_A hq,d.eval hq,← he,mul_pos_iff]
  simp only [hn,hn.not_gt,and_false,and_true,false_or]

theorem weak_interval (hi : i+1 < d.m) {t : ℝ}
    (ht : d.atIndex i ≤ t) (ht' : t ≤ d.atIndex (i+1)) : Weak S (d.A i) (d.vec t) := by
  intro q hq
  by_cases h : q = p
  · subst q
    exact (signed_zero.mpr (d.val_pivot t)).ge
  have hq' := mem_erase.mpr ⟨h,hq⟩
  obtain ⟨j,hj,he⟩ := d.index hq'
  rw [signed,d.eval hq',← he]
  rcases le_or_gt j i with hji | hij
  · have hx : 0 ≤ t-d.atIndex j := sub_nonneg.mpr ((d.mono hj (by omega) hji).trans ht)
    simp only [d.positive_after hi hj hq' he hji]
    split <;> rename_i hs
    · exact mul_nonneg hs.le hx
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) hx)
  · have hx : t-d.atIndex j ≤ 0 := sub_nonpos.mpr (ht'.trans (d.mono hi hj hij))
    simp only [d.positive_before hi hj hq' he hij]
    split <;> rename_i hs
    · exact mul_nonneg_of_nonpos_of_nonpos hs.le hx
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hs) hx)

theorem differs (hi : i+1 < d.m) (hj : j+1 < d.m) (hij : i < j) : d.A i ≠ d.A j := by
  obtain ⟨q,hq,he⟩ := d.witness hi
  have h₁ := d.positive_before hi hi hq he (by omega)
  have h₂ := d.positive_after hj hi hq he hij
  intro h
  rw [h] at h₁
  rcases lt_or_gt_of_ne (d.avoids q hq) with hn | hn
  · exact hn.not_gt (h₂.mp (h₁.mpr hn))
  · exact hn.not_gt (h₁.mp (h₂.mpr hn))

theorem inj (hi : i+1 < d.m) (hj : j+1 < d.m) (h : d.A i = d.A j) : i = j := by
  rcases lt_trichotomy i j with he | he | he
  · exact (d.differs hi hj he h).elim
  · exact he
  · exact (d.differs hj hi he h.symm).elim

theorem step (hi : i+2 < d.m) (hq : q ∈ S.erase p) :
    q ∈ d.A (i+1) ↔ if q ∈ d.L (i+1) then q ∉ d.A i else q ∈ d.A i := by
  have hi' : i+1 < d.m := by omega
  obtain ⟨j,hj,he⟩ := d.index hq
  by_cases hm : q ∈ d.L (i+1)
  · have he' := (d.L_iff hq (i+1)).mp hm
    rw [ite_eq_left hm,d.positive_after hi hi' hq he' le_rfl,
      d.positive_before hi' hi' hq he' (by omega)]
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (not_lt.mp h) (d.avoids q hq).symm⟩
  · have hne : j ≠ i+1 := fun h => hm ((d.L_iff hq _).mpr (h ▸ he))
    rw [ite_eq_right hm]
    rcases lt_or_gt_of_ne hne with hn | hn
    · rw [d.positive_after hi hj hq he (by omega),d.positive_after hi' hj hq he (by omega)]
    · rw [d.positive_before hi hj hq he hn,d.positive_before hi' hj hq he (by omega)]

def sweep : Sweep S p where
  m := d.m
  L := d.L
  A := d.A
  distinct _ _ := d.distinct
  line _ := d.determined
  cover _ := d.cover
  wall _ := d.wall
  inj _ _ := d.inj
  left _ hi := ⟨_,d.weak_interval hi le_rfl ((d.mid_between hi).1.le.trans
    (d.mid_between hi).2.le),fun _ => Iff.rfl⟩
  right _ hi := ⟨_,d.weak_interval hi ((d.mid_between hi).1.le.trans
    (d.mid_between hi).2.le) le_rfl,fun _ => Iff.rfl⟩
  step _ hi _ hq he := d.step hi (mem_erase.mpr ⟨he,hq⟩)
  fixed _ _ := mem_insert_self _ _

end PencilChart

theorem sweep_exists (hp : p ∈ S) : Nonempty (Sweep S p) := by
  obtain ⟨d⟩ := pencilChart_exists hp
  exact ⟨d.sweep⟩

end Orchard.Dual

#print axioms Orchard.Dual.PencilChart.wall
#print axioms Orchard.Dual.PencilChart.weak_interval
#print axioms Orchard.Dual.PencilChart.inj
#print axioms Orchard.Dual.PencilChart.step
#print axioms Orchard.Dual.sweep_exists
