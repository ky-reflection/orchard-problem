import Orchard.DualAntipode
import Orchard.Sweep

/-!
# A second sweep on the same ordered directions

Negate all tests except the pivot. This selects the other side of
each gap after the antipodal identification. A test at the very first
direction has constant sign on all the open gaps, so the two chamber
lists are disjoint.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual.Sweep

variable {S : Finset Point} {p q : Point} {i j : ℕ} (w : Sweep S p)

def other (i : ℕ) : Finset Point := flip (S \ w.A i) p

theorem mem_other (hq : q ∈ S.erase p) (i : ℕ) : q ∈ w.other i ↔ q ∉ w.A i := by
  rw [other,mem_flip (mem_erase.mp hq).1,mem_sdiff,and_iff_right (mem_erase.mp hq).2]

theorem other_wall (hi : i+1 < w.m) :
    w.other i ∈ chambers S ∧ p ∈ sides S (w.other i) := by
  have hp := antipode_side (w.wall i hi).1 (w.wall i hi).2
  exact ⟨flip_chamber hp,flip_side hp⟩

theorem other_inj (hi : i+1 < w.m) (hj : j+1 < w.m) (h : w.other i = w.other j) :
    i = j := by
  have he := congrArg (fun A => flip A p) h
  simp only [other,flip_flip] at he
  have hs := congrArg (fun A => S \ A) he
  rw [double_antipode (w.wall i hi).1,double_antipode (w.wall j hj).1] at hs
  exact w.inj i j hi hj hs

theorem other_vertex (hj : j < w.m)
    (h : ∃ x, Weak S (w.A i) x ∧ ∀ t : Point, val t x = 0 ↔ t ∈ w.L j) :
    ∃ x, Weak S (w.other i) x ∧ ∀ t : Point, val t x = 0 ↔ t ∈ w.L j := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨opposite x,hx.antipode.flip ?_,?_⟩
  · rw [val_opposite,neg_eq_zero,he]
    exact (w.line j hj).2
  · intro t
    rw [val_opposite,neg_eq_zero,he]

def mirror : Sweep S p where
  m := w.m
  L := w.L
  A := w.other
  distinct := w.distinct
  line := w.line
  cover := w.cover
  wall _ := w.other_wall
  inj _ _ := w.other_inj
  left i hi := w.other_vertex (by omega) (w.left i hi)
  right i hi := w.other_vertex hi (w.right i hi)
  step i hi t ht he := by
    rw [w.mem_other (mem_erase.mpr ⟨he,ht⟩),w.mem_other (mem_erase.mpr ⟨he,ht⟩),
      w.step i hi t ht he]
    split <;> simp
  fixed i hi := by
    rw [other,mem_flip_self,mem_sdiff]
    exact fun h => h.2 (w.fixed i hi)

theorem first_constant (hq : q ∈ S.erase p) (hl : q ∈ w.L 0)
    (hi : i+1 < w.m) : q ∈ w.A i ↔ q ∈ w.A 0 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    have hn : q ∉ w.L (i+1) := by
      intro h
      obtain ⟨ha,hp⟩ := w.line 0 (by omega)
      obtain ⟨hb,hp'⟩ := w.line (i+1) (by omega)
      exact w.distinct 0 (i+1) (by omega) (by omega) (by omega)
        ((line_unique (mem_lines.mp ha).1 hp hl hne.symm).trans
          (line_unique (mem_lines.mp hb).1 hp' h hne.symm).symm)
    rw [w.step i hi q hm hne,ite_eq_right hn]
    exact ih (by omega)

theorem disjoint_mirror (hi : i+1 < w.m) (hj : j+1 < w.m) :
    w.A i ≠ w.mirror.A j := by
  obtain ⟨hl,_⟩ := w.line 0 (by omega)
  have hc := (mem_lines.mp hl).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  obtain ⟨ha,ha'⟩ := mem_pointsOn.mp ha
  obtain ⟨hb,hb'⟩ := mem_pointsOn.mp hb
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ S.erase p, q ∈ w.L 0 := by
    by_cases he : a = p
    · exact ⟨b,mem_erase.mpr ⟨fun h => hab (he.trans h.symm),hb⟩,hb'⟩
    · exact ⟨a,mem_erase.mpr ⟨he,ha⟩,ha'⟩
  intro he
  have hu := (w.first_constant hq hq' hi).trans (w.first_constant hq hq' hj).symm
  rw [he,show w.mirror.A j = w.other j from rfl,w.mem_other hq] at hu
  exact (fun hn => hn (hu.mp hn)) (fun h => hu.mpr h h)

end Orchard.Dual.Sweep

#print axioms Orchard.Dual.Sweep.mirror
#print axioms Orchard.Dual.Sweep.disjoint_mirror
