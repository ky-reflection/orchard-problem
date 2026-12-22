import Orchard.PencilBand
import Orchard.PencilDistance

/-!
# A counted gap between actual grid marks

The only interior assumption is positivity of the discriminant.
Lift the three ordered roots to the smooth real locus, measure
their lengths in common site units and count interior sites on
all three lifts. The resulting gap is suitable for the sextic test.
-/

noncomputable section
open scoped Classical
open Set

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)}
  {a b δ : ℝ} {s : ℝ → ℝ}

structure Joined (p : PencilAxes K) (P : Finset (Pt K)) (a b : ℝ) : Prop where
  lt : a < b
  left : p.Marked P a
  right : p.Marked P b
  positive : ∀ t ∈ Ioo a b, 0 < p.profile.discr.eval t

namespace Joined

theorem visible (h : p.Joined P a b) (t) (ht : t ∈ Icc a b) : p.profile.Visible t := by
  rcases ht.1.eq_or_lt with rfl|h₁
  · exact h.left.visible
  rcases ht.2.eq_or_lt with rfl|h₂
  · exact h.right.visible
  exact PencilProfile.visible_of_pos (h.positive t ⟨h₁,h₂⟩)

theorem three (h : p.Joined P a b) (t) (ht : t ∈ Ioo a b) :
    p.profile.Three t (p.profile.lower t) (p.profile.middle t) (p.profile.upper t) :=
  (h.visible t (Ioo_subset_Icc_self ht)).strict (h.positive t ht)

theorem lower (h : p.Joined P a b) : p.Branch p.profile.lower a b :=
  ⟨PencilProfile.lower_cont h.visible,fun t ht => (h.visible t ht).lower_root,
    fun t ht => (h.three t ht).simple.1⟩

theorem middle (h : p.Joined P a b) : p.Branch p.profile.middle a b :=
  ⟨PencilProfile.middle_cont h.visible,fun t ht => (h.visible t ht).middle_root,
    fun t ht => (h.three t ht).simple.2.1⟩

theorem upper (h : p.Joined P a b) : p.Branch p.profile.upper a b :=
  ⟨PencilProfile.upper_cont h.visible,fun t ht => (h.visible t ht).upper_root,
    fun t ht => (h.three t ht).simple.2.2⟩

theorem measure (h : p.Joined P a b) (hc : GridClosed P) (hs : GridScale P δ)
    (hr : p.Branch s a b) :
    ∃ x : ℝ → Pt K, p.Tracks x s a b ∧
      Nonempty (ArcLength (p.motion s) a b δ ((innerSites P x a b).card+1)) := by
  obtain ⟨x,ha,hb,hx,harc⟩ := hr.lift hc h.left h.right h.lt
  exact ⟨x,hx,harc.length h.lt hr.motion_cont (fun t ht => p.speed_ne (hr.simple t ht)) hs ha hb⟩

theorem counted (h : p.Joined P a b) (hc : GridClosed P) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ Nonempty (p.profile.Gap i j a b) ∧
      2*(i+j) ≤ (p.band P (Ioo a b)).card + 3 := by
  obtain ⟨δ,hs⟩ := hc.scale
  obtain ⟨x,hx,⟨f⟩⟩ := h.measure hc hs h.lower
  obtain ⟨y,hy,⟨q⟩⟩ := h.measure hc hs h.middle
  obtain ⟨z,hz,⟨g⟩⟩ := h.measure hc hs h.upper
  obtain ⟨hg,he⟩ := p.distances h.three h.lt hs.1 (Nat.succ_pos _) f g q
  have hp := hx.packed (P := P) hy hz h.positive
  exact ⟨_,_,Nat.succ_pos _,Nat.succ_pos _,hg,by omega⟩

end Joined
end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.Joined.measure
#print axioms Orchard.ProjectiveCubic.PencilAxes.Joined.counted
