import research.phase86.PoleStepHex
/-! Only the two long central runs need the two-line alternative.
No support hypothesis is needed for the other transverse runs. -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section
variable {S : Finset Point} {h : ℕ} {p q : Point}

structure Axes (H : Hex S h) where
  X : Set Point
  Y : Set Point
  Z : Set Point
  lineX : IsLine X
  lineY : IsLine Y
  lineZ : IsLine Z
  richX : 5 ≤ (pointsOn S X).card
  richY : 5 ≤ (pointsOn S Y).card
  richZ : 5 ≤ (pointsOn S Z).card
  px : ∀ i, Within h i → H.P i ∈ X
  qy : ∀ i, Within h i → H.Q i ∈ Y
  rz : ∀ i, Within h i → H.R i ∈ Z

namespace Axes
variable {H : Hex S h} (D : Axes H)

theorem p_off {i : ℤ} (hi : Within h i) : H.P i ∉ D.Y ∧ H.P i ∉ D.Z := by
  have ha := H.cell hi (zero h) (by simpa using hi)
  exact ⟨ha.swap.avoids D.lineY (Nat.le_trans (by decide) D.richY) (D.qy _ (zero _)),
    ha.swap_last.swap.avoids D.lineZ (Nat.le_trans (by decide) D.richZ)
      (D.rz _ (by simpa using hi))⟩

theorem q_off {i : ℤ} (hi : Within h i) : H.Q i ∉ D.X ∧ H.Q i ∉ D.Z := by
  have ha := H.cell (zero h) hi (by simpa using hi)
  exact ⟨ha.avoids D.lineX (Nat.le_trans (by decide) D.richX) (D.px _ (zero _)),
    ha.swap.swap_last.swap.avoids D.lineZ (Nat.le_trans (by decide) D.richZ)
      (D.rz _ (by simpa using hi))⟩

theorem r_off {i : ℤ} (hi : Within h i) : H.R i ∉ D.X ∧ H.R i ∉ D.Y := by
  have ha := H.cell (zero h) hi (by simpa using hi)
  rw [zero_add] at ha
  exact ⟨ha.swap_last.avoids D.lineX (Nat.le_trans (by decide) D.richX) (D.px _ (zero _)),
    ha.swap.swap_last.avoids D.lineY (Nat.le_trans (by decide) D.richY) (D.qy _ hi)⟩

theorem distinct : D.X ≠ D.Y ∧ D.Y ≠ D.Z ∧ D.Z ≠ D.X := by
  exact ⟨fun he => (D.p_off (zero h)).1 (he ▸ D.px _ (zero h)),
    fun he => (D.q_off (zero h)).2 (he ▸ D.qy _ (zero h)),
    fun he => (D.r_off (zero h)).1 (he ▸ D.rz _ (zero h))⟩

end Axes

theorem from_strips (hs : Spans S) (seed : Arm S q p (h+1))
    (hseed : TwoLines seed.d.partners)
    (rows : ∀ i, Within h i → ∃ d : Arm S (seed.Q i) q h,
      (i = 0 → TwoLines d.d.partners)) :
    ∃ G : Hex S h, G.P 0 = p ∧ G.Q 0 = q ∧ G.R 0 = seed.R 0 ∧ Nonempty (Axes G) := by
  choose w hw using rows
  obtain ⟨D,hd⟩ := Rows.orient_all hs w
  have h0 : TwoLines (D.row 0 (zero h)).d.partners := by
    rw [hd]
    exact hw _ (zero h) rfl
  obtain ⟨X,Z,hX,hZ,bX,bZ,hxz⟩ := Sync.split_axes seed.inside.valid hseed
  obtain ⟨Y,_,hY,_,bY,_,hy⟩ := Sync.split_axes (D.row 0 (zero h)).inside.valid h0
  obtain ⟨a,b,c⟩ := D.hex_zero
  refine ⟨D.hex,a,b,c,⟨⟨X,Y,Z,hX,hY,hZ,seed.inside.valid.five.trans bX,
    (D.row 0 (zero h)).inside.valid.five.trans bY,seed.inside.valid.five.trans bZ,?_,?_,?_⟩⟩⟩
  · exact fun _ hi => (hxz _ (seed.bound (enlarged hi))).1
  · intro i hi
    change D.Q 0 i ∈ Y
    rw [D.getQ (zero _)]
    exact (hy _ ((D.row 0 (zero h)).bound hi)).1
  · exact fun _ hi => (hxz _ (seed.bound (enlarged hi))).2

#print axioms Axes.p_off
#print axioms Axes.q_off
#print axioms Axes.r_off
#print axioms Axes.distinct
#print axioms from_strips
end
end OrchardAudit86.Weave
