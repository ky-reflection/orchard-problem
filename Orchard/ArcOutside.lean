import Orchard.ArcMidpoint

/-!
# Loss of every omitted point

A large-loss difference already forces a large row. When both
differences to the endpoints have low loss, their internal
representations force the argument of the outside point to be at
least two pi minus six times the radius in absolute value.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Real

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {w : OrchardFibre.Frame}
  {κ a b x y z g : G} {A U : Finset G} {ψ : G → ℝ} {k : ℕ}
  {D : Finset (G × G)} {degree : G → ℤ}

namespace ArcWindow

variable (h : ArcWindow w κ A U ψ a b) (hb : ArcBudget w κ A k D degree)
include h hb

theorem endpoint_distance (hx : x ∈ A) (hy : y ∈ arcInside U ψ a b)
    (hg : ((lostBy A (y-x)).card:ℤ) ≤ w.M)
    (hs : |ψ x| < 2*π - 6 * arcRadius w (w.c + arcPrice w κ A a b)) :
    |ψ x - ψ y| ≤ ψ b - ψ a := by
  obtain ⟨z,hz⟩ := h.low_internal hb hg
  obtain ⟨hz,ht⟩ := mem_arcSources.mp hz
  have h₁ := _root_.abs_le.mp (h.inside_bound hy)
  have h₂ := _root_.abs_le.mp (h.inside_bound hz)
  have h₃ := _root_.abs_le.mp (h.inside_bound ht)
  obtain ⟨hy,_,_⟩ := mem_arcInside.mp hy
  obtain ⟨hz,hz₁,hz₂⟩ := mem_arcInside.mp hz
  obtain ⟨ht,ht₁,ht₂⟩ := mem_arcInside.mp ht
  have hu := h.translated hb hg hx (by rwa [add_sub_cancel])
  have he := h.pair_eq hu ht hy hz (by abel)
    (abs_lt.mpr (by constructor <;> linarith only [h₁,h₂,h₃,abs_lt.mp hs]))
  exact _root_.abs_le.mpr (by constructor <;> linarith only [he,hz₁,hz₂,ht₁,ht₂])

theorem remote_angle (hx : x ∈ A \ arcInside U ψ a b)
    (h₁ : ((lostBy A (a-x)).card:ℤ) ≤ w.M)
    (h₂ : ((lostBy A (b-x)).card:ℤ) ≤ w.M) :
    x ∈ U ∧ 2*π - 6 * arcRadius w (w.c + arcPrice w κ A a b) ≤ |ψ x| := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hu := h.translated hb h₁ hx (by rw [add_sub_cancel]; exact h.pivots h.left)
  refine ⟨hu,?_⟩
  by_contra! he
  have ha := _root_.abs_le.mp (h.endpoint_distance hb hx (h.cover h.left) h₁ he)
  have hb := _root_.abs_le.mp (h.endpoint_distance hb hx (h.cover h.right) h₂ he)
  exact hn (mem_arcInside.mpr ⟨hu,by linarith only [hb],by linarith only [ha]⟩)

theorem remote_loss (hx : x ∈ A \ arcInside U ψ a b) :
    w.c + w.z (arcPrice w κ A a b) ≤ ((missingRow κ A x).card:ℤ) := by
  have hd := h.outside hx
  have hl := h.losses
  unfold OrchardFibre.Frame.z OrchardFibre.Frame.d
  dsimp only
  rcases hb.gap h.ready (a-x) with ha|ha
  · rcases hb.gap h.ready (b-x) with hb'|hb'
    · obtain ⟨hu,he⟩ := h.remote_angle hb hx ha hb'
      obtain ⟨_,ha',hr⟩ := h.radius
      have hi := arc_triple_sine h.ready.2.2.2.2.1 ha'.le hr (h.abs_le x) he (h.sine _ hu)
      omega
    have := card_lostBy_sub_le_rows κ A x b
    omega
  have := card_lostBy_sub_le_rows κ A x a
  omega

theorem remote_degree (hx : x ∈ A \ arcInside U ψ a b) :
    w.z (arcPrice w κ A a b) ≤ degree x := by
  have := h.remote_loss hb hx
  have := hb.row_bound (mem_sdiff.mp hx).1
  omega

end ArcWindow
end Orchard

#print axioms Orchard.ArcWindow.endpoint_distance
#print axioms Orchard.ArcWindow.remote_angle
#print axioms Orchard.ArcWindow.remote_loss
#print axioms Orchard.ArcWindow.remote_degree
