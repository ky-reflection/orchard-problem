import Orchard.TurnObstruction

/-!
# The two turns bordering an opening

Across the first or the last direction of a pencil chart all original
signs on that direction change together. These two changes connect
the opening sector to the inner gaps, with a possible exchange of
banks. The original sides at the ends can therefore be recovered by
the same endpoint rule as in the interior.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A B : Finset Point} {p x : Point} {l : Set Point}

def Crossed (S A B : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ q ∈ S.erase p, q ∈ B ↔ if q ∈ l then q ∉ A else q ∈ A

theorem Crossed.weak (h : Crossed S A B p l) (hp : p ∈ l)
    (hv : ∃ v, Weak S B v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ l) :
    ∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ l := by
  obtain ⟨v,hw,he⟩ := hv
  refine ⟨v,?_,he⟩
  intro q hq
  by_cases hm : q ∈ l
  · exact (signed_zero.mpr ((he q).mpr hm)).ge
  have hne : q ≠ p := fun h => hm (h.symm ▸ hp)
  have hh := h q (mem_erase.mpr ⟨hne,hq⟩)
  rw [ite_eq_right hm] at hh
  rw [← signed_congr hh]
  exact hw q hq

theorem Crossed.right_failure (h : Crossed S A B p l)
    (ha : A ∈ positiveSides S p) (hb : B ∈ positiveSides S p)
    (hg : Good S A) (hx : x ∈ sides S A) (hxp : x ≠ p) (hxl : x ∈ l)
    (hl : l ∈ lines S) (hp : p ∈ l) (hn : ¬ Tri S (flip A x)) :
    ¬ RightTri S B p l := by
  have hap := (mem_filter.mp (mem_filter.mp ha).1).2
  obtain ⟨r,hr⟩ := RealRows.Regular.third (sides_subset _ _ hap) (sides_subset _ _ hx) hxp.symm
    (hg.2 _ hap _ hx hxp.symm)
  have he := line_unique (mem_lines.mp hl).1 hp hxl hxp.symm
  subst l
  have heq : B = flip (flip A x) r := by
    ext t
    by_cases ht : t ∈ S
    · by_cases htp : t = p
      · subst t
        rw [mem_flip hr.pr,mem_flip hr.pq]
        exact iff_of_true (mem_filter.mp hb).2 (mem_filter.mp ha).2
      rw [h t (mem_erase.mpr ⟨htp,ht⟩),hr.mem_iff ht]
      by_cases hx' : t = x
      · subst t
        simp [mem_flip hr.qr]
      by_cases hr' : t = r
      · subst t
        simp [mem_flip hr.qr.symm]
      simp only [htp,hx',hr',or_self,ite_false,mem_flip hx',mem_flip hr']
    · have hx' : t ≠ x := fun h => ht (h.symm ▸ hr.q_mem)
      have hr' : t ≠ r := fun h => ht (h.symm ▸ hr.r_mem)
      rw [mem_flip hr',mem_flip hx']
      exact iff_of_false
        (fun h => ht ((mem_chambers.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 h))
        (fun h => ht ((mem_chambers.mp hg.1.1).1 h))
  intro ht
  rw [heq] at ht
  have hv := ht r (flip_side (hg.1.rotate hx hap hr.swap)) hr.pr.symm hr.col
  rw [flip_flip] at hv
  exact hn hv

namespace PencilChart

variable (d : PencilChart S p)

theorem first_signed (hm : 2 ≤ d.m) {q : Point} (hq : q ∈ S.erase p) :
    q ∈ d.A 0 ↔ if q ∈ d.L 0 then 0 < rate p q d.c else rate p q d.c < 0 := by
  split
  · next h => exact d.positive_after hm (by omega) hq ((d.L_iff hq 0).mp h) le_rfl
  · next h =>
      obtain ⟨i,hi,he⟩ := d.index hq
      have hn : i ≠ 0 := fun h' => h ((d.L_iff hq 0).mpr (h' ▸ he))
      exact d.positive_before hm hi hq he (by omega)

theorem last_signed (hm : 2 ≤ d.m) {q : Point} (hq : q ∈ S.erase p) :
    q ∈ d.A (d.m-2) ↔ if q ∈ d.L (d.m-1) then rate p q d.c < 0 else 0 < rate p q d.c := by
  split
  · next h => exact d.positive_before (by omega) (by omega) hq ((d.L_iff hq _).mp h) (by omega)
  · next h =>
      obtain ⟨i,hi,he⟩ := d.index hq
      have hn : i ≠ d.m-1 := fun h' => h ((d.L_iff hq _).mpr (h' ▸ he))
      exact d.positive_after (by omega) hi hq he (by omega)

variable {d : PencilChart S p}

theorem EndSigns.neighbors (h : d.EndSigns A) (hm : 2 ≤ d.m) :
    (Crossed S A (d.sweep.A 0) p (d.L 0) ∨
      Crossed S A (d.sweep.mirror.A 0) p (d.L 0)) ∧
    (Crossed S A (d.sweep.A (d.m-2)) p (d.L (d.m-1)) ∨
      Crossed S A (d.sweep.mirror.A (d.m-2)) p (d.L (d.m-1))) := by
  rcases h with h | h
  · refine ⟨Or.inr ?_,Or.inl ?_⟩
    · intro q hq
      rw [show d.sweep.mirror.A 0 = d.sweep.other 0 from rfl,d.sweep.mem_other hq,
        show d.sweep.A 0 = d.A 0 from rfl,d.first_signed hm hq,h q hq]
      split
      · rfl
      · exact ⟨fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq).symm,fun hl => hl.not_gt⟩
    · intro q hq
      change q ∈ d.A (d.m-2) ↔ _
      rw [d.last_signed hm hq,h q hq]
      split
      · exact ⟨fun hl => hl.not_gt,fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq)⟩
      · rfl
  · refine ⟨Or.inl ?_,Or.inr ?_⟩
    · intro q hq
      change q ∈ d.A 0 ↔ _
      rw [d.first_signed hm hq,h q hq]
      split
      · exact ⟨fun hl => hl.not_gt,fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq).symm⟩
      · rfl
    · intro q hq
      rw [show d.sweep.mirror.A (d.m-2) = d.sweep.other (d.m-2) from rfl,d.sweep.mem_other hq,
        show d.sweep.A (d.m-2) = d.A (d.m-2) from rfl,d.last_signed hm hq,h q hq]
      split
      · rfl
      · exact ⟨fun hn => lt_of_le_of_ne (not_lt.mp hn) (d.avoids q hq),fun hl => hl.not_gt⟩

theorem EndSigns.endpoint (h : d.EndSigns A) (hm : 2 ≤ d.m) (ha : A ∈ positiveSides S p)
    (hg : Good S A) (hx : x ∈ sides S A) (hxp : x ≠ p) :
    x ∈ d.L 0 ∨ x ∈ d.L (d.m-1) := by
  have hp := (mem_filter.mp (mem_filter.mp ha).1).2
  obtain ⟨hl,hr⟩ := h.neighbors hm
  have h₀ := d.determined (i := 0) (by omega)
  have h₁ := d.determined (i := d.m-1) (by omega)
  have hw₀ : ∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ d.L 0 := by
    rcases hl with h|h
    · exact h.weak h₀.2 (d.sweep.left 0 hm)
    · exact h.weak h₀.2 (d.sweep.mirror.left 0 hm)
  have hw₁ : ∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ d.L (d.m-1) := by
    have hi : d.m-2+1 < d.m := by omega
    have he : d.m-2+1 = d.m-1 := by omega
    rcases hr with h|h
    · have ht := d.sweep.right (d.m-2) hi
      rw [he] at ht
      exact h.weak h₁.2 ht
    · have ht := d.sweep.mirror.right (d.m-2) hi
      rw [he] at ht
      exact h.weak h₁.2 ht
  have ht : Patch S A 0 := hg
  obtain ⟨a,_,ha',he,hax⟩ := Dual.endpoint ht hp h₀.1 h₀.2 hw₀
  obtain ⟨b,_,hb',he',hbx⟩ := Dual.endpoint ht hp h₁.1 h₁.2 hw₁
  have hab : a ≠ b := by
    intro heq
    subst b
    exact d.distinct (by omega) (by omega) (by omega) (he.symm.trans he')
  have hf : Face S A p a b := ⟨hg.1,hp,hax,hbx,ha'.pq,hb'.pq,hab⟩
  rcases (hf.cases hx).resolve_left hxp with rfl | rfl
  · left
    rw [← he]
    exact right_mem_line _ _
  · right
    rw [← he']
    exact right_mem_line _ _

end PencilChart
end Orchard.Dual

#print axioms Orchard.Dual.Crossed.right_failure
#print axioms Orchard.Dual.PencilChart.EndSigns.neighbors
#print axioms Orchard.Dual.PencilChart.EndSigns.endpoint
