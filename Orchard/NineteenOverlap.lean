import Orchard.NineteenProjective
import Mathlib.Data.Fintype.Sum

/-!
# Retaining a projective copy of a subset of the nineteen points

The target is an arbitrary finite affine set. Its points and the entire
projective image of the seed are placed in one common chart. Only the
retained points of the image must be finite in the target's original chart.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen
open Homogeneous

/-- Re-express the target points in an auxiliary common chart. -/
def rechart (u v : ℝ) (p : Point) : Point := (lift p).affine u v

variable {T : Finset Point} {u v : ℝ} (hT : ∀ p ∈ T, (lift p).den u v ≠ 0)
include hT

theorem rechart_inj : Set.InjOn (rechart u v) ↑T := by
  intro p hp q hq he
  obtain ⟨c, _, hc⟩ := (affine_eq_iff (hT p hp) (hT q hq)).mp he
  have h : 1 = c := by simpa [lift, scale] using congrArg Homogeneous.z hc
  rw [← h] at hc
  exact Prod.ext (by simpa [lift, scale] using congrArg Homogeneous.x hc)
    (by simpa [lift, scale] using congrArg Homogeneous.y hc)

theorem rechart_triples : triples (T.image (rechart u v)) = triples T := by
  let f : T → Point := Subtype.val
  let g := rechart u v ∘ f
  have hf : Function.Injective f := Subtype.val_injective
  have hg : Function.Injective g := fun p q h => hf (rechart_inj hT p.property q.property h)
  have hfg (i j : T) : onLine g i j = onLine f i j := by
    ext k
    rw [onLine, onLine, mem_filter, mem_filter]
    apply and_congr_right
    intro _
    change Collinear ((lift i.val).affine u v) ((lift j.val).affine u v)
      ((lift k.val).affine u v) ↔ Collinear i.val j.val k.val
    rw [collinear_affine_iff (hT _ i.property) (hT _ j.property) (hT _ k.property),
      det_lift, sub_eq_zero]
    rfl
  have h₁ := six_mul_triples_index f hf
  have h₂ := six_mul_triples_index g hg
  have e : univ.image f = T := by
    rw [← attach_eq_univ]
    exact attach_image_val
  have e' : univ.image g = T.image (rechart u v) := by rw [show g = rechart u v ∘ f by rfl,
    ← image_image, e]
  rw [e] at h₁
  rw [e'] at h₂
  simp only [hfg] at h₂
  omega

omit hT
namespace Frame

variable (M : Frame) {t : ℝ}

/-- The target points which are projectively equal to an image label. -/
def retained (t : ℝ) (T : Finset Point) : Finset Point :=
  T.filter fun p => ∃ i, Proportional (M.act (projective t i)) (lift p)

theorem common_chart (ht : cubic t = 0) (T : Finset Point) :
    ∃ u v : ℝ, (∀ i, (M.act (projective t i)).den u v ≠ 0) ∧
      (∀ p ∈ T, (lift p).den u v ≠ 0) := by
  let f : Fin 19 ⊕ T → Homogeneous := Sum.elim (fun i => M.act (projective t i))
    (fun p => lift p.1)
  have hv : ∀ i, (f i).Valid := by
    rintro (i | p)
    · exact M.valid_act (valid ht i)
    · exact Or.inr (Or.inr one_ne_zero)
  obtain ⟨u, v, h⟩ := exists_chart f hv
  exact ⟨u, v, fun i => h (.inl i), fun p hp => h (.inr ⟨p, hp⟩)⟩

theorem retained_card (ht : cubic t = 0)
    (ha : ∀ i, (M.act (projective t i)).den u v ≠ 0)
    (hT : ∀ p ∈ T, (lift p).den u v ≠ 0) :
    ((M.model ht ha).set ∩ T.image (rechart u v)).card = (M.retained t T).card := by
  have e : (M.model ht ha).set ∩ T.image (rechart u v) =
      (M.retained t T).image (rechart u v) := by
    ext q
    rw [mem_inter, mem_image, mem_image]
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp hq
      exact ⟨p, mem_filter.mpr ⟨hp, i, (affine_eq_iff (ha i) (hT p hp)).mp hi⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp', i, hi⟩ := mem_filter.mp hp
      exact ⟨mem_image.mpr ⟨i, mem_univ _, (affine_eq_iff (ha i) (hT p hp')).mpr hi⟩,
        p, hp', rfl⟩
  rw [e, card_image_of_injOn]
  exact (rechart_inj hT).mono (show (↑(M.retained t T) : Set Point) ⊆ ↑T from
    fun _ hp => (mem_filter.mp hp).1)

/-- The bound covers a projective image in which any of the unretained
labels may be at infinity in the original chart of the target. -/
theorem retention (ht : cubic t = 0) (hc : T.card = 20)
    (h : 16 ≤ (M.retained t T).card) : triples T ≤ 55 := by
  obtain ⟨u, v, ha, hT⟩ := M.common_chart ht T
  rw [← rechart_triples hT]
  apply (M.profile ht ha).retention
  · rw [card_image_of_injOn (rechart_inj hT), hc]
  · rw [M.retained_card ht ha hT]
    exact h

theorem edit_upper (ht : cubic t = 0) (hc : T.card = 20) :
    triples T ≤ editBound (19 - (M.retained t T).card) := by
  obtain ⟨u, v, ha, hT⟩ := M.common_chart ht T
  have he := card_sdiff_add_card_inter (M.model ht ha).set (T.image (rechart u v))
  rw [M.retained_card ht ha hT, (M.model ht ha).card] at he
  rw [← rechart_triples hT, show 19 - (M.retained t T).card =
    ((M.model ht ha).set \ T.image (rechart u v)).card by omega]
  apply (M.profile ht ha).edit_upper
  rw [card_image_of_injOn (rechart_inj hT), hc]

/-- The frame used for the explicit example attaining 55. -/
def standard : Frame where
  a := ⟨84, 0, 2⟩
  b := ⟨0, 84, 4⟩
  c := ⟨0, 0, 1⟩
  nonsingular := by norm_num [det]

theorem standard_retains (ht : cubic t = 0) :
    configuration t ⊆ standard.retained t (insert extra (configuration t)) := by
  intro p hp
  refine mem_filter.mpr ⟨mem_insert_of_mem hp, ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  refine ⟨i, _, avoids ht i, ?_⟩
  rw [← canonical_label ht]
  apply Homogeneous.ext <;> simp only [standard, act, canonical, den] <;> ring

/-- The optimum in this class, allowing any invertible real projectivity. -/
theorem best_projective (ht : cubic t = 0) {m : ℕ} (hm : 16 ≤ m) (hm' : m ≤ 19) :
    IsGreatest {v : ℕ | ∃ (T : Finset Point) (M : Frame), T.card = 20 ∧
      m ≤ (M.retained t T).card ∧ triples T = v} 55 := by
  constructor
  · refine ⟨insert extra (configuration t), standard, ?_, ?_, insert_extra ht⟩
    · rw [card_insert_of_notMem (extra_outside ht), card_configuration ht]
    · apply le_trans _ (card_le_card (standard_retains ht))
      rw [card_configuration ht]
      exact hm'
  · rintro _ ⟨T, F, hc, hr, rfl⟩
    exact F.retention ht hc (hm.trans hr)

end Frame
end Orchard.Nineteen

#print axioms Orchard.Nineteen.rechart_triples
#print axioms Orchard.Nineteen.Frame.retained_card
#print axioms Orchard.Nineteen.Frame.retention
#print axioms Orchard.Nineteen.Frame.edit_upper
#print axioms Orchard.Nineteen.Frame.best_projective
