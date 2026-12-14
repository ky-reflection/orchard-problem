import Orchard.NineteenFrame
import Orchard.NineteenPullback

/-!
# The exceptional configuration under an arbitrary projectivity

We first apply the same nonsingular linear transformation to all
nineteen original homogeneous vectors. Any affine chart avoiding the
resulting nineteen points gives a seed satisfying the retention bounds.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Nineteen
open Homogeneous

/-- The homogeneous coordinate change used to obtain the small integral
coefficient table. It is defined on the line at infinity as well. -/
def canonical (p : Homogeneous) : Homogeneous := ⟨84*p.x, 84*p.y, p.den 2 4⟩

theorem canonical_valid {p : Homogeneous} (hp : p.Valid) : (canonical p).Valid := by
  unfold Valid at hp ⊢
  unfold canonical
  contrapose! hp
  have hx : p.x = 0 := (mul_eq_zero.mp hp.1).resolve_left (by norm_num)
  have hy : p.y = 0 := (mul_eq_zero.mp hp.2.1).resolve_left (by norm_num)
  exact ⟨hx, hy, by simpa [den, hx, hy] using hp.2.2⟩

theorem canonical_det (p q r : Homogeneous) :
    det (canonical p) (canonical q) (canonical r) = 84^2 * det p q r := by
  simp only [canonical, den, det]
  ring

theorem canonical_label {t : ℝ} (ht : cubic t = 0) (i : Fin 19) :
    canonical (projective t i) = (lift (point t i)).scale ((projective t i).den 2 4) := by
  rw [chart_eq ht]
  have h := avoids ht i
  apply Homogeneous.ext
  · simp only [scale, lift, stretch, affine, canonical, mul_left_comm _ (84 : ℝ), mul_div_cancel₀ _ h]
  · simp only [scale, lift, stretch, affine, canonical, mul_left_comm _ (84 : ℝ), mul_div_cancel₀ _ h]
  · simp only [scale, lift, canonical, mul_one]

theorem canonical_incidence {t : ℝ} (ht : cubic t = 0) {i j : Fin 19} {x : Homogeneous}
    (he : det (projective t i) (projective t j) x = 0) :
    det (lift (point t i)) (lift (point t j)) (canonical x) = 0 := by
  have h := canonical_det (projective t i) (projective t j) x
  have h₁ : (canonical x).scale 1 = canonical x := by simp [scale]
  rw [he, mul_zero, canonical_label ht, canonical_label ht, ← h₁, det_scale] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (avoids ht i) (avoids ht j)) one_ne_zero)

namespace Frame

variable (M : Frame) {t u v : ℝ} (ht : cubic t = 0)
  (ha : ∀ i, (M.act (projective t i)).den u v ≠ 0)

/-- A charted image of the nineteen points is a model of the incidence list. -/
def model (ht : cubic t = 0) (ha : ∀ i, (M.act (projective t i)).den u v ≠ 0) : Model where
  pt := fun i => (M.act (projective t i)).affine u v
  incidence := by
    intro i j k
    rw [collinear_affine_iff (ha i) (ha j) (ha k), M.det_act, mul_eq_zero,
      or_iff_right M.nonsingular]
    exact det_iff ht i j k

theorem pullback : (M.model ht ha).Pullback t := by
  intro p _
  let r := unshear p u v
  refine ⟨canonical (M.back r), canonical_valid (M.valid_back (valid_unshear p u v)), ?_⟩
  intro i j h
  apply canonical_incidence ht
  rw [M.det_back]
  have hr : r.den u v ≠ 0 := by rw [show r = unshear p u v by rfl, den_unshear]; exact one_ne_zero
  apply (collinear_affine_iff (ha i) (ha j) hr).mp
  rw [show r = unshear p u v by rfl, affine_unshear]
  exact h

theorem profile : Profile (M.model ht ha).set :=
  (M.model ht ha).profile ht (M.pullback ht ha)

end Frame
end Orchard.Nineteen

#print axioms Orchard.Nineteen.canonical_incidence
#print axioms Orchard.Nineteen.Frame.pullback
#print axioms Orchard.Nineteen.Frame.profile
