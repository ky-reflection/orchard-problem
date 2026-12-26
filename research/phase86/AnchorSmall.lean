import research.phase86.AnchorMeasure
import research.phase86.PoleStepRotate
import research.phase86.PoleStepTilt

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo

abbrev Tiny (S : Finset Point) := Weave.Triple S 2

def Tiled (S : Finset Point) (V₀ : Finset (Set Point)) : Prop :=
  ∀ l ∈ V₀, ∃ H : Hex S 4, Nonempty (Axes H) ∧ line (H.P 0) (H.Q 0) = l

def Original (S : Finset Point) (V₀ : Finset (Set Point)) (G : Tiny S) : Prop :=
  line (G.P 0) (G.Q 0) ∈ V₀

variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point}

def HasAxes (S : Finset Point) (V₀ : Finset (Set Point)) (A : Point → Point → Set Point) :=
  ∀ G : Tiny S, Original S V₀ G →
    A (G.Q 0) (G.P 0) = G.axisP ∧ A (G.P 0) (G.Q 0) = G.axisQ ∧
    A (G.P 0) (G.R 0) = G.axisR

theorem tiled_ordered (tile : Tiled S V₀) : Ordered S V₀ 2 := by
  intro p q r reg hl
  obtain ⟨H,⟨D⟩,e⟩ := tile _ hl
  exact H.ordered D reg e.symm

theorem assign_small (sp : Spans S) (tile : Tiled S V₀) :
    ∃ A, Measured S V₀ A 2 ∧ HasAxes S V₀ A := by
  obtain ⟨B,hB⟩ := assign_axes sp (by decide : 1 ≤ 2) (tiled_ordered tile)
  refine ⟨B,hB,?_⟩
  intro G ok
  have hg := G.cell (Weave.zero _) (Weave.zero _) (Weave.zero _) (by decide)
  obtain ⟨H,D,hp,hq,hr,x,y,z⟩ := hB _ _ _ hg ok
  obtain ⟨x₀,y₀,z₀⟩ := base_read H D (by decide)
  rw [hp,hq,hr] at x₀ y₀ z₀
  obtain ⟨x₁,y₁,z₁⟩ := base_read G.hex G.axes (by decide)
  exact ⟨x.trans (base_unique sp hg.swap x₀ x₁),y.trans (base_unique sp hg y₀ y₁),
    z.trans (base_unique sp hg.swap_last z₀ z₁)⟩

theorem tiny_ordered (tile : Tiled S V₀) (reg : Regular S p q r)
    (hl : line p q ∈ V₀) :
    ∃ G : Tiny S, G.P 0 = p ∧ G.Q 0 = q ∧ G.R 0 = r := by
  obtain ⟨H,⟨D⟩,e⟩ := tile _ hl
  let G : Tiny S := H.balanced D
  have ht := H.cell (Weave.zero _) (Weave.zero _) (by omega)
  rw [zero_add] at ht
  have he := e.symm
  have ap := (ht.mem_iff reg.p_mem).mp (he ▸ left_mem_line p q)
  have aq := (ht.mem_iff reg.q_mem).mp (he ▸ right_mem_line p q)
  have lock (W : Tiny S) (a : W.P 0 = p) (b : W.Q 0 = q) :
      ∃ T : Tiny S, T.P 0 = p ∧ T.Q 0 = q ∧ T.R 0 = r := by
    have hs := W.cell (Weave.zero _) (Weave.zero _) (Weave.zero _) (by decide)
    rw [a,b] at hs
    exact ⟨W,a,b,hs.unique reg⟩
  rcases ap with a|a|a <;> rcases aq with b|b|b
  · exact (reg.pq (a.trans b.symm)).elim
  · exact lock G a.symm b.symm
  · exact lock G.rotate.rotate.swap a.symm b.symm
  · exact lock G.swap a.symm b.symm
  · exact (reg.pq (a.trans b.symm)).elim
  · exact lock G.rotate a.symm b.symm
  · exact lock G.rotate.rotate a.symm b.symm
  · exact lock G.rotate.swap a.symm b.symm
  · exact (reg.pq (a.trans b.symm)).elim

variable (G : Tiny S)

theorem reg0 : Regular S (G.P 0) (G.Q 0) (G.R 0) :=
  G.cell (Weave.zero _) (Weave.zero _) (Weave.zero _) (by decide)

theorem tiny_P {i : ℤ} (hi : Within 2 i) : G.P i ∈ S :=
  (G.cell hi (Weave.zero _) (show Within 2 (-i) by omega) (by omega)).p_mem

theorem tiny_Q {i : ℤ} (hi : Within 2 i) : G.Q i ∈ S :=
  (G.cell (Weave.zero _) hi (show Within 2 (-i) by omega) (by omega)).q_mem

theorem tiny_R {i : ℤ} (hi : Within 2 i) : G.R i ∈ S :=
  (G.cell (Weave.zero _) (show Within 2 (-i) by omega) hi (by omega)).r_mem

theorem tiny_gap (cut : Cut S τ) (sp : Spans S) {i j : ℤ}
    (hi : Within 2 i) (hj : Within 2 j) (ne : j=i+1 ∨ j=i-1) :
    Neighbors (columns S τ (G.Q 0)) (slope τ (G.Q 0) (G.P i)) (slope τ (G.Q 0) (G.P j)) ∧
    Neighbors (columns S τ (G.P 0)) (slope τ (G.P 0) (G.Q i)) (slope τ (G.P 0) (G.Q j)) ∧
    Neighbors (columns S τ (G.R 0)) (slope τ (G.R 0) (G.P i)) (slope τ (G.R 0) (G.P j)) := by
  have h (a : ℤ) (ha : Within 2 a) (hb : Within 2 (a+1)) :=
    And.intro (G.hex.q_gap cut sp (by decide) ha hb)
      (And.intro (G.hex.p_gap cut sp ha hb) (G.hex.r_gap cut sp (by decide) ha hb))
  rcases ne with e|e
  · subst j; exact h i hi hj
  · rw [show i=j+1 by omega]
    obtain ⟨a,b,c⟩ := h j hj (by omega)
    exact ⟨a.symm,b.symm,c.symm⟩

#print axioms tiled_ordered
#print axioms assign_small
#print axioms tiny_ordered
#print axioms reg0
#print axioms tiny_P
#print axioms tiny_Q
#print axioms tiny_R
#print axioms tiny_gap
end
end OrchardAudit86.Anchor
