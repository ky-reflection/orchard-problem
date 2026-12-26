import research.phase86.PoleStepPoles
import research.phase86.FiberTotal
/-! The finite GP bound on an original Orchard point set. The real input
is a collection of unordered triple lines, each with a local nonconcurrent
grid. The proof constructs the common chart, tickets, polar consistency,
shortest ports and neighboring-column fans before invoking the sweep. -/

open Orchard Orchard.RealRows Orchard.Dual Finset
namespace OrchardAudit86.Weave
open GP GP.Local Anchor
open scoped Classical
noncomputable section
variable {S : Finset Point} {τ ε : ℝ} {n k : ℕ}

structure Family (S : Finset Point) (U : Finset (Set Point)) (n : ℕ) (τ : ℝ) where
  G : U → Triple S n
  eq : ∀ L, (G L).base = L.val
  gp : ∀ L, (G L).GPCase τ
  least : ∀ L, (G L).Smallest

namespace Family
variable {U : Finset (Set Point)} (F : Family S U n τ)

def grids (H : Tilted S τ ε) (hs : Spans S) (hn : 2 ≤ n) :
    Grids H.sweep U.attach (fun L : U => Tilted.loc τ ε L.val) where
  u := fun L => (F.G L).ticket τ ε
  v := fun L => (F.G L).rotate.rotate.ticket τ ε
  w := fun L => (F.G L).rotate.ticket τ ε
  P := fun L => (F.G L).corner τ ε
  Q := fun L => (F.G L).rotate.rotate.corner τ ε
  R := fun L => (F.G L).rotate.corner τ ε
  inject := H.inject
  unique := by
    intro L _ J _ he
    have lm : L.val ∈ lines S := F.eq L ▸ (F.G L).base_mem
    have jm : J.val ∈ lines S := F.eq J ▸ (F.G J).base_mem
    exact Subtype.ext (H.distinct lm jm (congrArg Prod.fst he))
  data := by
    intro L _
    have a := (F.G L).reg
    have e : line ((F.G L).P 0) ((F.G L).R 0) = L.val :=
      (line_unique a.isLine (left_mem_line _ _) a.col a.pr).symm.trans (F.eq L)
    have t := H.true_column a.swap_last
    rw [e] at t
    exact t
  p_on L _ := (F.G L).corner_hits H
  q_on L _ := (F.G L).rotate.rotate.corner_hits H
  r_on L _ := (F.G L).rotate.corner_hits H
  corners L _ := (F.G L).corner_distinct H (F.gp L)
  left L _ := (F.G L).disk H hs hn (F.eq L)
  mid L _ := (F.G L).rotate.rotate.disk H hs hn
    ((F.G L).rotate.rotate_base.trans ((F.G L).rotate_base.trans (F.eq L)))
  right L _ := (F.G L).rotate.disk H hs hn ((F.G L).rotate_base.trans (F.eq L))
  small_v := by
    intro L _
    rw [(F.G L).size H,(F.G L).rotate.rotate.size H]
    exact Nat.cast_le.mpr (F.least L).2
  small_w := by
    intro L _
    rw [(F.G L).size H,(F.G L).rotate.size H]
    exact Nat.cast_le.mpr (F.least L).1

theorem long (H : Tilted S τ ε) (hs : Spans S) (hn : 2 ≤ n) :
    (F.grids H hs hn).Long n :=
  fun L _ => (F.G L).long H hs hn (F.eq L)

theorem upper (H : Tilted S τ ε) (hs : Spans S) (hn : 2 ≤ n) (L : U) :
    (H.sweep.hits ((F.grids H hs hn).u L).2.1
        ((F.grids H hs hn).u L).2.2).card ≤ maxLine S := by
  change (H.sweep.hits (Tilted.loc τ ε (F.G L).axisP).1
      (Tilted.loc τ ε (F.G L).axisP).2).card ≤ _
  rw [H.hits (F.G L).p_axis]
  exact le_sup (f := fun J => (pointsOn S J).card) (F.G L).p_axis

end Family

theorem gp_bound (U : Finset (Set Point))
    (cut : Cut S τ) (span : Spans S) (hk : 2 ≤ k) (hn : 4 ≤ S.card)
    (hm : k^2 * maxLine S ≤ S.card)
    (cover : ∀ L ∈ U, ∃ (H : Hex S (k^3+2)) (W : Axes H),
      L = line (H.P 0) (H.Q 0) ∧
      ¬Collinear (address τ W.X) (address τ W.Y) (address τ W.Z)) :
    k*U.card ≤ 2*gpConstant 6 routeFactor*S.card^2 := by
  have g (L : U) : ∃ D : Triple S (k^3),
      D.base = L.val ∧ D.GPCase τ ∧ D.Smallest := by
    obtain ⟨H,W,e,h⟩ := cover L L.2
    obtain ⟨D,hd,gp,sm⟩ := (H.balanced W).first_short (τ := τ) h
    exact ⟨D,hd.trans e.symm,gp,sm⟩
  choose G eq gp least using g
  let F : Family S U (k^3) τ := ⟨G,eq,gp,least⟩
  obtain ⟨ε,H⟩ := tilt_exists cut
  have hb : 2 ≤ k^3 := le_trans (by decide : 2 ≤ 2^3) (Nat.pow_le_pow_left hk _)
  have result := (F.grids H span hb).count hk (F.long H span hb) hn hm
    (fun L _ => F.upper H span hb L)
  rw [card_attach] at result
  exact result

#print axioms Family.grids
#print axioms Family.long
#print axioms Family.upper
#print axioms gp_bound
end
end OrchardAudit86.Weave
