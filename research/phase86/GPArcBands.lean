import research.phase86.GPArcLoad

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section
variable {ι : Type*} {F : Finset (Finset Point)} {n v l M A P : ℕ}
variable (w : ParamRanking F n v l M) (a : Family ι) (B : ℕ)

def calm := a.arcs.filter (fun e => (stamps w a e).card < B)
def bucket (e : ι) := (w.rank (a.track e) (a.left e) - w.base (a.left e)) / B
def bottom (e : ι) := w.base (a.left e) + bucket w a B e * B
def close (b t : ℕ) := w.base t ≤ b + 2*B ∧ b ≤ w.base t + w.width t + B
def visits (e : ι) := (range n).filter (fun t =>
  a.left e ≤ t ∧ t ≤ a.right e ∧ close w B (bottom w a B e) t)

namespace Witness
variable {w a B} (h : Witness w a A P)
include h

theorem narrow {e : ι} (he : e ∈ calm w a B) {t : ℕ} (hl : a.left e ≤ t) (hr : t ≤ a.right e) :
    bottom w a B e ≤ w.rank (a.track e) t + B ∧ w.rank (a.track e) t ≤ bottom w a B e + 2*B := by
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  unfold stamps at hb
  rw [Nat.card_Ico] at hb
  have hp : 0 < B := Nat.zero_lt_of_lt hb
  have hx := h.valid e ha
  have h₁ := (h.first e ha).2.1
  have h₂ := Nat.div_mul_le_self (w.rank (a.track e) (a.left e) - w.base (a.left e)) B
  have h₃ := Nat.lt_div_mul_add (a := w.rank (a.track e) (a.left e) - w.base (a.left e)) hp
  have h₄ := w.moves _ hx _ _ hl
  have h₅ := w.mono _ hx hr
  unfold bottom bucket
  omega

theorem end_close {e : ι} (he : e ∈ calm w a B) :
    close w B (bottom w a B e) (a.right e) := by
  have ha := (mem_filter.mp he).1
  obtain ⟨_,hl,hr⟩ := h.last e ha
  obtain ⟨h₁,h₂⟩ := h.narrow he (h.ordered e ha).le le_rfl
  exact ⟨hl.trans h₂,h₁.trans (Nat.add_le_add_right hr _)⟩

theorem past_cost (hB : 1 ≤ B) (t : ℕ) :
    ((calm w a B).filter (fun e => t ∈ visits w a B e)).card ≤
      (w.width t+7*B)*A := by
  let U := (calm w a B).filter (fun e => t ∈ visits w a B e)
  let J := Icc (w.base t-3*B) (w.base t + w.width t + 3*B)
  have cost : U.card ≤ J.card * A := by
    apply pay_const U J (fun e => w.rank (a.track e) t)
    · intro e he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      obtain ⟨_,hl,hr,h₁,h₂⟩ := mem_filter.mp ht
      have h₃ := h.narrow he hl hr
      exact mem_Icc.mpr (by omega)
    · intro j _
      let V := U.filter fun e => w.rank (a.track e) t = j
      by_cases hn : V.Nonempty
      · obtain ⟨z,hz⟩ := hn
        obtain ⟨hz,hj⟩ := mem_filter.mp hz
        have hz' := h.valid z (mem_filter.mp (mem_filter.mp hz).1).1
        apply le_trans _ (h.load (a.track z) t)
        apply card_le_card
        intro e he
        obtain ⟨he,ht⟩ := mem_filter.mp he
        obtain ⟨he,ha⟩ := mem_filter.mp he
        obtain ⟨_,hl,hr,_⟩ := mem_filter.mp ha
        have he' := (mem_filter.mp he).1
        exact mem_filter.mpr ⟨he',w.inject t (h.valid _ he') hz' (ht.trans hj.symm),hl,hr⟩
      · change V.card ≤ A
        rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; exact Nat.zero_le _
  apply cost.trans
  apply Nat.mul_le_mul_right
  unfold J
  rw [Nat.card_Icc]
  omega

theorem visit_total (hB : 1 ≤ B) :
    (∑ e ∈ calm w a B, (visits w a B e).card) ≤ (v+7*n*B)*A := by
  rw [Rich.count_hits (calm w a B) (range n) (visits w a B) (fun _ _ => filter_subset _ _)]
  apply (sum_le_sum (fun t _ => h.past_cost hB t)).trans
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,card_range]
  rw [show n*(7*B)=7*n*B by ring]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right w.volume _)

end Witness
#print axioms Witness.narrow
#print axioms Witness.end_close
#print axioms Witness.past_cost
#print axioms Witness.visit_total
end
end OrchardAudit86.GP.Arc
