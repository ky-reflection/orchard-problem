import research.phase86.GPST
import research.phase86.GPSTCalc
import research.phase86.LinearSweep

/-! A finite rich-incidence estimate for affine lines, including horizontal
    lines, with no requirement of distinct abscissae of the events. -/
namespace OrchardAudit86
open Finset Orchard
open scoped Classical
noncomputable section

namespace GP.Rich.Sweep
variable {A : Type*} {s : Sweep A} {k P V : ℕ}

theorem rich_labels (hr : s.rich k) (hne : s.events.Nonempty) :
    k ≤ s.labels.card := by
  obtain ⟨p,hp⟩ := hne
  exact (hr p hp).trans (card_filter_le _ _)

theorem empty_mass (he : ¬ s.events.Nonempty) : s.I = 0 := by
  unfold I
  rw [count_hits s.labels s.events s.hit s.sub,not_nonempty_iff_eq_empty.mp he,sum_empty]

theorem rich_incidence (hr : s.rich k) (hp : s.pair P) (w : s.Ranking V)
    (hp' : 1 ≤ P) (hk : (16*(P*(3+P)))^2 ≤ k) :
    s.I*k^2 ≤ sweepConst P V*(s.labels.card*k^2+s.labels.card^2) := by
  by_cases he : s.events.Nonempty
  · exact solve hp' hk (rich_labels hr he) (mass_rich hr)
      (fun _ g => sweep_ineq hp w g)
  · rw [empty_mass he,zero_mul]
    exact Nat.zero_le _

/-- Distinct original labels cannot coincide at two distinct events. -/
theorem pair_dual (hp : s.pair 1) :
    ∀ a b : A, a ≠ b →
       (s.events.filter fun p =>
         a ∈ s.labels.filter (fun z => p ∈ s.hit z) ∧
         b ∈ s.labels.filter (fun z => p ∈ s.hit z)).card ≤ 1 := by
  intro a b hne
  apply card_le_one.mpr
  intro p hpa q hqa
  by_contra hpq
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hpa
  obtain ⟨_,ha',hb'⟩ := mem_filter.mp hqa
  apply hne
  exact card_le_one.mp (hp p q hpq) a
    (mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp ha').2⟩) b
    (mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,(mem_filter.mp hb').2⟩)

theorem raw_pairs (hr : s.rich k) (hp : s.pair 1) (hk : 2 ≤ k) :
    s.I ≤ s.labels.card^2 := by
  let f := fun p => s.labels.filter (fun z => p ∈ s.hit z)
  have h := off_cost s.events s.labels f (fun _ _ => filter_subset _ _) (pair_dual hp)
  rw [one_mul] at h
  unfold I
  rw [count_hits s.labels s.events s.hit s.sub]
  apply le_trans _ h
  apply sum_le_sum
  intro p hpm
  have h₂ : 2 ≤ (f p).card := hk.trans (hr p hpm)
  have ht := Nat.mul_le_mul_right (f p).card h₂
  change (f p).card ≤ _
  rw [offDiag_card]
  omega

end GP.Rich.Sweep

namespace Sweep.Lines

variable {A : Type} (s : Lines A)

theorem rich_incidence_large (E : Finset Point) {k : ℕ}
    (h : (s.events E).rich k) (hk : 4096 ≤ k) :
    (s.events E).I*k^2 ≤ 65566*(s.labels.card*k^2+s.labels.card^2) := by
  by_cases he : (s.events E).events.Nonempty
  · have hn : 0 < s.labels.card := (show 0 < k by omega).trans_le
      (GP.Rich.Sweep.rich_labels h he)
    obtain ⟨a,_⟩ := card_pos.mp hn
    let _ : Nonempty A := ⟨a⟩
    obtain ⟨w⟩ := s.ranking E
    exact GP.Rich.Sweep.rich_incidence h (s.pair E) w (by decide) hk
  · rw [GP.Rich.Sweep.empty_mass he,zero_mul]
    exact Nat.zero_le _

theorem rich_incidence (E : Finset Point) {k : ℕ}
    (h : (s.events E).rich k) (hk : 2 ≤ k) :
    (s.events E).I*k^2 ≤ 16777216*(s.labels.card*k^2+s.labels.card^2) := by
  by_cases h₁ : 4096 ≤ k
  · exact (s.rich_incidence_large E h h₁).trans
      (Nat.mul_le_mul_right _ (by decide : 65566 ≤ 16777216))
  · have h₂ : k^2 ≤ 16777216 :=
      Nat.pow_le_pow_left (le_of_not_ge h₁) 2
    have h₃ : (s.events E).I ≤ s.labels.card^2 := GP.Rich.Sweep.raw_pairs h (s.pair E) hk
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul h₂ (h₃.trans (Nat.le_add_left _ _))

theorem rich_hits (E : Finset Point) {k : ℕ}
    (h : ∀ p ∈ E, k ≤ (s.hits p.1 p.2).card) (hk : 2 ≤ k) :
    (∑ p ∈ E, (s.hits p.1 p.2).card)*k^2 ≤
      16777216*(s.labels.card*k^2+s.labels.card^2) := by
  have hit (p : Point) (hp : p ∈ E) :
      ((s.events E).labels.filter fun a => p ∈ (s.events E).hit a) = s.hits p.1 p.2 := by
    ext a
    simp [events,hits,hp]
  have hr : (s.events E).rich k := by
    intro p hp
    rw [hit p hp]
    exact h p hp
  have hu := s.rich_incidence E hr hk
  have heq : (s.events E).I = ∑ p ∈ E, (s.hits p.1 p.2).card := by
    unfold GP.Rich.Sweep.I
    rw [GP.Rich.count_hits _ _ _ (s.events E).sub]
    exact sum_congr rfl fun p hp => congrArg card (hit p hp)
  rwa [heq] at hu

end Sweep.Lines

#print axioms GP.Rich.Sweep.rich_labels
#print axioms GP.Rich.Sweep.empty_mass
#print axioms GP.Rich.Sweep.rich_incidence
#print axioms GP.Rich.Sweep.pair_dual
#print axioms GP.Rich.Sweep.raw_pairs
#print axioms Sweep.Lines.rich_incidence_large
#print axioms Sweep.Lines.rich_incidence
#print axioms Sweep.Lines.rich_hits

end
end OrchardAudit86
