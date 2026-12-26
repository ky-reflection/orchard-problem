import research.phase86.GPSTReal

namespace OrchardAudit86.Sweep.Lines
open Finset Orchard
open scoped Classical
noncomputable section

variable {A : Type} {T : Type*} (s : Lines A)

/-- A point-axis ticket is injected into a label and an event point on the
dual sweep. Its actual event multiplicity dominates the threshold r. -/
structure RichTickets (U : Finset T) (r : ℝ) where
  code : T → A × Point
  inj : Set.InjOn code ↑U
  incident : ∀ u ∈ U, (code u).1 ∈ s.hits (code u).2.1 (code u).2.2
  rich : ∀ u ∈ U, r ≤ ((s.hits (code u).2.1 (code u).2.2).card : ℝ)

namespace RichTickets
variable {s} {U : Finset T} {r : ℝ} (w : s.RichTickets U r)

include w
theorem count (hr : 2 ≤ r) :
    U.card * ⌈r⌉₊^2 ≤ 16777216*(s.labels.card * ⌈r⌉₊^2 + s.labels.card^2) := by
  let ev := fun u => (w.code u).2
  let E := U.image ev
  have h (p : Point) (hp : p ∈ E) : ⌈r⌉₊ ≤ (s.hits p.1 p.2).card := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact Nat.ceil_le.mpr (w.rich u hu)
  have hk : 2 ≤ ⌈r⌉₊ := by
    exact_mod_cast hr.trans (Nat.le_ceil r)
  apply le_trans _ (s.rich_hits E h hk)
  apply Nat.mul_le_mul_right
  have mass := sum_fiberwise_of_maps_to (s := U) (t := E) (g := ev)
    (fun u hu => mem_image_of_mem ev hu) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at mass
  rw [← mass]
  apply sum_le_sum
  intro p _
  apply card_le_card_of_injOn (fun u => (w.code u).1)
  · intro u hu
    obtain ⟨hu',eq⟩ := mem_filter.mp hu
    change (w.code u).2 = p at eq
    rw [← eq]
    exact w.incident u hu'
  · intro u hu v hv eq
    exact w.inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
      (Prod.ext eq ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))

theorem scale_bound (hr : 2 ≤ r) :
    (U.card : ℝ)*r^2 ≤ 16777216*((s.labels.card : ℝ)*r^2+s.labels.card^2) := by
  let k := ⌈r⌉₊
  have hk : r ≤ (k : ℝ) := Nat.le_ceil _
  have hr₀ : 0 < r := by linarith
  have hk₀ : 0 < (k : ℝ) := hr₀.trans_le hk
  have h₁ : (U.card : ℝ)*(k:ℝ)^2 ≤
      16777216*((s.labels.card : ℝ)*(k:ℝ)^2+s.labels.card^2) := by
    exact_mod_cast w.count hr
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hk 2)
    (sq_nonneg (s.labels.card : ℝ))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk₀)
  linarith only [h₂,h₃]

theorem small (hr : 2 ≤ r) (hn : r^2 ≤ s.labels.card) :
    (U.card : ℝ)*r^2 ≤ 33554432*(s.labels.card : ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg s.labels.card)
  linarith only [w.scale_bound hr,h]

theorem large (hr : 2 ≤ r) (hn : (s.labels.card : ℝ) ≤ r^2) :
    (U.card : ℝ) ≤ 33554432*s.labels.card := by
  have h := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg s.labels.card)
  have hp : 0 < r := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [w.scale_bound hr,h]

end RichTickets

#print axioms RichTickets.count
#print axioms RichTickets.scale_bound
#print axioms RichTickets.small
#print axioms RichTickets.large

end
end OrchardAudit86.Sweep.Lines
