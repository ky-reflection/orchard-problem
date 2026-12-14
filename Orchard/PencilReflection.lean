import Orchard.PencilVelocity

/-!
# Chord reflection reverses the intrinsic velocity

Away from coincidences the secant expression is a differentiable
homogeneous representative. Testing the velocity at the fixed
reflector makes both scale factors explicit.
-/

noncomputable section
open scoped Classical
open Filter Topology

namespace Orchard.ProjectiveCubic

open Homogeneous (det)
open OrchardPlane (Form)

variable {F : Form ℝ} {P R V : Homogeneous} {s t : ℝ}

theorem secant_tangent_rate (h : TangentRate F P V s) (hr : value F R = 0)
    (hp : value F (secant F R P) = 0) (h₁ : D F P R ≠ 0) (h₂ : D F R P ≠ 0)
    {a b : ℝ}
    (ht : D F (secant F R P) (comb (comb R P a b) V 1 (-D F R P)) = 0) :
    TangentRate F (secant F R P) (comb (comb R P a b) V 1 (-D F R P)) (-s) := by
  have hd : D F (secant F R P) R = -(D F R P)^2*D F P R := by
    rw [secant,D_comb_left,hr]
    ring
  have he : det (secant F R P) (comb (comb R P a b) V 1 (-D F R P)) R =
      (D F R P)^2 * det P V R := by
    dsimp only [secant,comb,det]
    ring
  apply tangentRate_of_transverse hp ht
    (hd.symm ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h₂)) h₁ : D F (secant F R P) R ≠ 0)
  rw [he,hd,h R]
  ring

variable {K : Curve} {x : ℝ → Pt K} {r : Pt K}

/-- A speed witnessed in any local choice of representatives. -/
def CurveRate (x : ℝ → Pt K) (t s : ℝ) : Prop :=
  ∃ X V, (∀ᶠ u in 𝓝 t, Represents (x u) (X u)) ∧
    CoordDeriv X t V ∧ TangentRate K.F (X t) V s

theorem CurveRate.limit (h : CurveRate x t s) : PointLimit x (𝓝 t) (x t) := by
  obtain ⟨X,V,hx,hd,_⟩ := h
  exact PointLimit.of_rep hd.approaches hx.self_of_nhds hx

theorem transverse_reflector {p r : Pt K} {X : Homogeneous} (hr : r ≠ p)
    (h₁ : star r p ≠ r) (h₂ : star r p ≠ p) (hp : Represents p X) :
    D K.F X r.rep ≠ 0 ∧ D K.F r.rep X ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := hp
  rw [D_scale,D_scale_right]
  refine ⟨mul_ne_zero (pow_ne_zero _ ha) ?_,mul_ne_zero ha ?_⟩
  · intro he
    have ht := (star_tangent_iff hr.symm).mpr he
    exact h₂ (by rw [← ht,star_star_right])
  intro he
  have ht := (star_tangent_iff hr).mpr he
  exact h₁ (by rw [← ht,star_star])

theorem CurveRate.reflect (h : CurveRate x t s) (hr : r ≠ x t)
    (h₁ : star r (x t) ≠ r) (h₂ : star r (x t) ≠ x t) :
    CurveRate (fun u => star r (x u)) t (-s) := by
  have hc : PointLimit (fun _ : ℝ => r) (𝓝 t) r :=
    ⟨_,approaches_const r.rep,Eventually.of_forall fun _ => represents_self _⟩
  have hsep := hc.separate h.limit hr
  obtain ⟨X,V,hx,hd,hv⟩ := h
  have hz : ∀ᶠ u in 𝓝 t, Represents (star r (x u)) (secant K.F r.rep (X u)) := by
    filter_upwards [hsep,hx] with u hu hu'
    exact represents_secant hu hu'
  obtain ⟨h₃,h₄⟩ := transverse_reflector hr h₁ h₂ hx.self_of_nhds
  obtain ⟨ha,hb⟩ := hd.secant_coefficients K.F r.rep
  have hd' := hd.combine r.rep ha.hasDerivAt hb.hasDerivAt
  have htan := hd'.tangent (F := K.F) (hz.mono fun _ hu => hu.zero)
  exact ⟨_,_,hz,hd',secant_tangent_rate hv r.zero hz.self_of_nhds.zero h₃ h₄ htan⟩

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.secant_tangent_rate
#print axioms Orchard.ProjectiveCubic.CurveRate.limit
#print axioms Orchard.ProjectiveCubic.CurveRate.reflect
