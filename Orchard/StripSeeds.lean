import Orchard.StripPropagation

/-!
# Four distinct seed rows avoiding any forbidden direction

On the transverse through the third right partner the rows meet four
distinct left partners. For each noncentral row there are two shifted
pairs using disjoint sets of columns. A line through the pivot can
block at most one of these pairs, even at the ends of a five-column
run.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Run.Valid

variable {S : Finset Point} {p w : Point} {d : Run} {i j k t : ℕ} {l : Set Point}
  (h : d.Valid S p)
include h

private theorem avoid (hl : IsLine l) (hp : p ∈ l)
    (hi : i < d.m) (hj : j < d.m) (hk : k < d.m) (ht : t < d.m)
    (hd : i ≠ k ∧ i ≠ t ∧ j ≠ k ∧ j ≠ t)
    (h₁ : Regular S w (d.q i) (d.r j)) (h₂ : Regular S w (d.q k) (d.r t)) :
    ∃ q ∈ d.partners, ∃ r ∈ d.partners, q ∉ l ∧ r ∉ l ∧ Regular S w q r := by
  have hu (a : ℕ) (ha : a < d.m) (hm : d.q a ∈ l ∨ d.r a ∈ l) : l = line p (d.q a) := by
    rcases hm with hq | hr
    · exact line_unique hl hp hq (h.central a ha).pq
    · exact (line_unique hl hp hr (h.central a ha).pr).trans (h.direction ha).symm
  have he (a : ℕ) (ha : a < d.m) (hm : l = line p (d.q a)) (hak : a ≠ k) (hat : a ≠ t) :
      d.q k ∉ l ∧ d.r t ∉ l :=
    ⟨fun hq => h.distinct a k ha hk hak (hm.symm.trans (hu k hk (Or.inl hq))),
      fun hr => h.distinct a t ha ht hat (hm.symm.trans (hu t ht (Or.inr hr)))⟩
  by_cases hc : d.q i ∈ l ∨ d.r j ∈ l
  · have ha : d.q k ∉ l ∧ d.r t ∉ l := hc.elim
      (fun hq => he i hi (hu i hi (Or.inl hq)) hd.1 hd.2.1)
      (fun hr => he j hj (hu j hj (Or.inr hr)) hd.2.2.1 hd.2.2.2)
    exact ⟨_,q_mem hk,_,r_mem ht,ha.1,ha.2,h₂⟩
  · exact ⟨_,q_mem hi,_,r_mem hj,fun hq => hc (Or.inl hq),fun hr => hc (Or.inr hr),h₁⟩

theorem four_rows (hw : OuterAt S d.q d.r 0 w) : ({p,d.u,d.v,w} : Finset Point).card = 4 := by
  have hn := h.five
  have ha := h.central 2 (by omega)
  have hb := h.plus 2 (by omega)
  have hc := (h.minus 1 (by omega)).swap_last
  have hd := hw.2.2
  have hpu := ha.first_diff hb (h.q_ne (by omega) (by omega) (by decide))
  have hpv := ha.first_diff hc (h.q_ne (by omega) (by omega) (by decide))
  have hpw := ha.first_diff hd (h.q_ne (by omega) (by omega) (by decide))
  have huv := hb.first_diff hc (h.q_ne (by omega) (by omega) (by decide))
  have huw := hb.first_diff hd (h.q_ne (by omega) (by omega) (by decide))
  have hvw := hc.first_diff hd (h.q_ne (by omega) (by omega) (by decide))
  simp [hpu,hpv,hpw,huv,huw,hvw]

theorem positive_path (hw : OuterAt S d.q d.r 0 w) : StripPath S p d.partners := by
  obtain ⟨F,hf,hu,hv,hw'⟩ := h.single_equation hw
  have hn := h.five
  have h₀ := h.central 0 (by omega)
  have h₁ := h.plus 0 (by omega)
  have h₂ := h.minus 0 (by omega)
  have h₃ := h.plus 2 (by omega)
  have h₄ := h.minus 2 (by omega)
  refine ⟨by rw [h.card]; omega,h.pairs,{p,d.u,d.v,w},F,by simp,?_,
    (h.four_rows hw).ge,hf,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [h₀.p_mem,h₁.p_mem,h₂.p_mem,hw.1.p_mem]
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hf.2.1,hu,hv,hw']
  · intro x hx hne l hl hp
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact h.avoid hl hp (by omega) (by omega) (by omega) (by omega) (by decide) h₁ h₃
    · exact h.avoid hl hp (by omega) (by omega) (by omega) (by omega) (by decide)
        h₂.swap_last h₄.swap_last
    · exact h.avoid hl hp (by omega) (by omega) (by omega) (by omega) (by decide) hw.1 hw.2.1

theorem path : StripPath S p d.partners := by
  have hn := h.five
  rcases h.outer 0 (by omega) with ⟨w,hw⟩ | ⟨w,hw⟩
  · exact h.positive_path hw
  · rw [← partners_flip]
    exact h.flip.positive_path hw

end Orchard.RealRows.Run.Valid

#print axioms Orchard.RealRows.Run.Valid.four_rows
#print axioms Orchard.RealRows.Run.Valid.path
