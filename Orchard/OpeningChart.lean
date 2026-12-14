import Orchard.DualSweep
import Orchard.SweepMirror

/-!
# Opening a sweep at a prescribed wall sector

A point strictly inside a chosen wall sector can be moved slightly
along the wall so that its first normal coordinate is nonzero. After
rescaling it becomes the direction at infinity of a pencil chart.
Neither bank of the sweep visits either of the two opening sectors.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A : Finset Point} {p q : Point}

theorem side_vector (ha : A ∈ chambers S) (hp : p ∈ sides S A) :
    ∃ x : V, val p x = 0 ∧ Strict (S.erase p) A x ∧ x.x ≠ 0 := by
  obtain ⟨x,hx,h⟩ := (mem_sides (mem_chambers.mp ha).1 (sides_subset _ _ hp)).mp hp
  by_cases hn : x.x = 0
  · let y : V := ⟨1,0,-p.1⟩
    obtain ⟨t,ht⟩ := h.move y
    exact ⟨_,by rw [val_mix,hx]; simp [val,y],ht,by simp [mix,y,hn]⟩
  · exact ⟨x,hx,h,hn⟩

namespace PencilChart

variable (d : PencilChart S p)

def EndSigns (A : Finset Point) : Prop :=
  (∀ q ∈ S.erase p, q ∈ A ↔ 0 < rate p q d.c) ∨
    (∀ q ∈ S.erase p, q ∈ A ↔ rate p q d.c < 0)

theorem open_at (ha : A ∈ chambers S) (hp : p ∈ sides S A) :
    ∃ e : PencilChart S p, e.EndSigns A := by
  obtain ⟨x,hx,h,hn⟩ := side_vector ha hp
  let c := x.y/x.x
  have he (q : Point) : val q x = x.x * rate p q c := by
    have hxy : x.x*c = x.y := mul_div_cancel₀ _ hn
    rw [rate,mul_add,← mul_assoc,hxy]
    unfold val at hx ⊢
    linarith only [hx]
  let e : PencilChart S p :=
    ⟨sides_subset _ _ hp,c,fun q hq hv => h.ne hq (by rw [he,hv,mul_zero])⟩
  refine ⟨e,?_⟩
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · right
    intro q hq
    rw [h.sign hq,he,mul_pos_iff]
    simp only [h₁,h₁.not_gt,false_and,true_and,false_or]
    rfl
  · left
    intro q hq
    rw [h.sign hq,he,mul_pos_iff_of_pos_left h₁]

variable {d : PencilChart S p}

theorem EndSigns.opposite (h : d.EndSigns A) :
    d.EndSigns (flip (S \ A) p) := by
  have he (q : Point) (hq : q ∈ S.erase p) : q ∈ flip (S \ A) p ↔ q ∉ A := by
    rw [mem_flip (mem_erase.mp hq).1,mem_sdiff,and_iff_right (mem_erase.mp hq).2]
  rcases h with h | h
  · right
    intro q hq
    rw [he q hq,h q hq]
    exact ⟨fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq),fun hl => hl.not_gt⟩
  · left
    intro q hq
    rw [he q hq,h q hq]
    exact ⟨fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq).symm,fun hl => hl.not_gt⟩

theorem EndSigns.missed (h : d.EndSigns A) {i : ℕ} (hi : i+1 < d.m) :
    d.sweep.A i ≠ A := by
  intro he
  change d.A i = A at he
  subst A
  rcases h with h | h
  · obtain ⟨q,hq,hq'⟩ := d.witness hi
    have hh := (d.positive_before hi hi hq hq' (by omega)).symm.trans (h q hq)
    rcases lt_or_gt_of_ne (d.avoids q hq) with ht | ht
    · exact ht.not_gt (hh.mp ht)
    · exact ht.not_gt (hh.mpr ht)
  · obtain ⟨q,hq,hq'⟩ := d.witness (show i < d.m by omega)
    have hh := (d.positive_after hi (by omega) hq hq' le_rfl).symm.trans (h q hq)
    rcases lt_or_gt_of_ne (d.avoids q hq) with ht | ht
    · exact ht.not_gt (hh.mpr ht)
    · exact ht.not_gt (hh.mp ht)

theorem EndSigns.missed_mirror (h : d.EndSigns A) {i : ℕ} (hi : i+1 < d.m) :
    d.sweep.mirror.A i ≠ A := by
  intro he
  apply h.opposite.missed hi
  rw [← he]
  change d.sweep.A i = flip (S \ flip (S \ d.sweep.A i) p) p
  rw [← antipode_flip _ d.hp,double_antipode (d.sweep.wall i hi).1,flip_flip]

end PencilChart
end Orchard.Dual

#print axioms Orchard.Dual.PencilChart.open_at
#print axioms Orchard.Dual.PencilChart.EndSigns.missed
#print axioms Orchard.Dual.PencilChart.EndSigns.missed_mirror
