import Orchard.ArcCommon

/-!
# Triple rules on the short arc

The two endpoints may be listed in either order. With an endpoint
partner the sum of two internal labels is literal. Two endpoint
partners force the common label, and an outside point cannot have
successful pairs into the arc with both endpoints.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b c e f x y z t u v : G} {A U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b)
include h


variable (hc : c ∈ arcCommon κ (arcInside U ψ a b) a b)
include hc

theorem label_at {r : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ A)
    (he : x+y+z=κ) (hlabel : ψ x + ψ y + r = ψ a + ψ b + ψ c)
    (hr : ψ a ≤ r ∧ r ≤ ψ b) :
    z ∈ arcInside U ψ a b ∧ ψ z = r := by
  have hu := h.closed _ hx _ hy _ hz he
  have hh := h.common_label hc hx hy hu he
  rw [← hlabel,unitAngle_add,unitAngle_add (ψ x+ψ y)] at hh
  have hp := mul_left_cancel₀ (Complex.exp_ne_zero _) hh
  have ht := unitAngle_equal hp (abs_lt.mpr (by
    constructor <;> linarith only [hr,h.principal a,h.principal b,h.principal z]))
  exact ⟨mem_arcInside.mpr ⟨hu,ht.symm ▸ hr⟩,ht⟩

theorem label_fibre (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ A)
    (he : x+y+z=κ) (ht : t ∈ arcInside U ψ a b)
    (hlabel : ψ x + ψ y + ψ t = ψ a + ψ b + ψ c) :
    z ∈ arcFibre U ψ t := by
  obtain ⟨hi,he⟩ := h.label_at hc hx hy hz he hlabel (mem_arcInside.mp ht).2
  exact mem_arcFibre.mpr ⟨(mem_arcInside.mp hi).1,he⟩

theorem common_partner (hx : x ∈ arcFibre U ψ c) (hy : y ∈ arcInside U ψ a b)
    (hz : z ∈ A) (he : x+y+z=κ) :
    z ∈ arcInside U ψ a b ∧ ψ z = ψ a + ψ b - ψ y := by
  obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
  obtain ⟨hy,hl,hr⟩ := mem_arcInside.mp hy
  exact h.label_at hc hx hy hz he (by linarith only [hx']) (by
    constructor <;> linarith only [hl,hr])

theorem endpoint_sum (hx : x ∈ arcFibre U ψ e)
    (he : ψ e + ψ f = ψ a + ψ b) (hf : f ∈ arcInside U ψ a b)
    (hy : y ∈ arcInside U ψ a b) (hz : z ∈ arcInside U ψ a b)
    (hs : x+y+z=κ) : ψ y + ψ z = ψ f + ψ c := by
  obtain ⟨hx,hx'⟩ := mem_arcFibre.mp hx
  obtain ⟨hy,hy₁,hy₂⟩ := mem_arcInside.mp hy
  obtain ⟨hz,hz₁,hz₂⟩ := mem_arcInside.mp hz
  obtain ⟨_,hf₁,hf₂⟩ := mem_arcInside.mp hf
  obtain ⟨_,hc₁,hc₂⟩ := mem_arcInside.mp (mem_arcCommon.mp hc).1
  have hp := h.common_label hc hx hy hz hs
  rw [add_assoc,←he,add_assoc (ψ e),hx',unitAngle_add,unitAngle_add (ψ e)] at hp
  exact unitAngle_equal (mul_left_cancel₀ (Complex.exp_ne_zero _) hp)
    (abs_lt.mpr (by constructor <;> linarith only [hy₁,hy₂,hz₁,hz₂,hf₁,hf₂,hc₁,hc₂,h.short]))

theorem outside_exclusive (hx : x ∈ A \ arcInside U ψ a b)
    (hu : u ∈ arcFibre U ψ a) (hv : v ∈ arcFibre U ψ b)
    (hy : y ∈ arcInside U ψ a b) (hz : z ∈ arcInside U ψ a b)
    (hs : u+y+x=κ) (ht : v+z+x=κ) : False := by
  have hu' := fibre_inside (h.cover h.left) hu
  have hv' := fibre_inside (h.cover h.right) hv
  have he := h.inside_pair hu' hy hv' hz (add_right_cancel (hs.trans ht.symm))
  have he' : ψ u + ψ y + ψ c = ψ a + ψ b + ψ c := by
    linarith only [he,(mem_arcFibre.mp hu).2,(mem_arcFibre.mp hv).2,
      (mem_arcInside.mp hy).2.2,(mem_arcInside.mp hz).2.1]
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hc' := (mem_arcCommon.mp hc).1
  exact hn (fibre_inside hc' (h.label_fibre hc (mem_arcFibre.mp hu).1
    (mem_arcInside.mp hy).1 hx hs hc' he'))

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.label_at
#print axioms Orchard.ArcWindow.common_partner
#print axioms Orchard.ArcWindow.endpoint_sum
#print axioms Orchard.ArcWindow.outside_exclusive
