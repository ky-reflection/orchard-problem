import research.phase86.GridCover
import research.phase86.PoleStepGlobal
import research.phase86.GPCenters
import Orchard.RegularSectors

/- The two counting arguments operate on disjoint sets of actual triple
lines. A single small concurrent witness gives precedence to AP. -/
namespace OrchardAudit86.Weave
open Finset Orchard Orchard.RealRows Orchard.Dual GP.Arc Anchor
open scoped Classical
noncomputable section
variable {S : Finset Point} {V : Finset (Set Point)} {h n k : ℕ} {τ : ℝ}

theorem smaller {i : ℤ} (hn : n ≤ h) (hi : Within n i) : Within h i := by omega

def Hex.trim (H : Hex S h) (hn : n ≤ h) : Hex S n where
  P := H.P
  Q := H.Q
  R := H.R
  pn a b := H.pn (smaller hn a) (smaller hn b)
  qn a b := H.qn (smaller hn a) (smaller hn b)
  rn a b := H.rn (smaller hn a) (smaller hn b)
  pnq a b := H.pnq (smaller hn a) (smaller hn b)
  pnr a b := H.pnr (smaller hn a) (smaller hn b)
  qnr a b := H.qnr (smaller hn a) (smaller hn b)
  cell a b c := H.cell (smaller hn a) (smaller hn b) (smaller hn c)
  faces a b c d e := H.faces (smaller hn a) (smaller hn b) (smaller hn c)
    (smaller hn d) (smaller hn e)

def Axes.trim {H : Hex S h} (W : Axes H) (hn : n ≤ h) : Axes (H.trim hn) where
  X := W.X
  Y := W.Y
  Z := W.Z
  lineX := W.lineX
  lineY := W.lineY
  lineZ := W.lineZ
  richX := W.richX
  richY := W.richY
  richZ := W.richZ
  px i hi := W.px i (smaller hn hi)
  qy i hi := W.qy i (smaller hn hi)
  rz i hi := W.rz i (smaller hn hi)

def concurrent (S : Finset Point) (τ : ℝ) (l : Set Point) :=
  ∃ (H : Hex S 4) (W : Axes H), l = line (H.P 0) (H.Q 0) ∧
    Collinear (address τ W.X) (address τ W.Y) (address τ W.Z)

def concurrentSet (S : Finset Point) (τ : ℝ) (V : Finset (Set Point)) :=
  V.filter (concurrent S τ)

theorem tiles (sub : V ⊆ tripleLines S) (ord : Ordered S V h) (l) (hl : l ∈ V) :
    ∃ H : Hex S h, Nonempty (Axes H) ∧ line (H.P 0) (H.Q 0) = l := by
  have m := sub hl
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (pointsOn S l).card by
    rw [(mem_tripleLines.mp m).2]; decide)
  obtain ⟨p,q,reg,e⟩ := named_triple m hr
  obtain ⟨H,x,y,_,W⟩ := ord p q r reg (e.symm ▸ hl)
  exact ⟨H,W,by rw [x,y,e]⟩

theorem four (sub : V ⊆ tripleLines S) (ord : Ordered S V h) (hh : 4 ≤ h) :
    ∀ l ∈ V, ∃ H : Hex S 4, Nonempty (Axes H) ∧ line (H.P 0) (H.Q 0) = l := by
  intro l hl
  obtain ⟨H,⟨W⟩,e⟩ := tiles sub ord l hl
  exact ⟨H.trim hh,⟨W.trim hh⟩,e⟩

theorem remainder (sub : V ⊆ tripleLines S) (ord : Ordered S V (k^3+2))
    (cut : Cut S τ) (span : Spans S) (hk : 2 ≤ k) (hn : 4 ≤ S.card)
    (hm : k^2 * maxLine S ≤ S.card) :
    k*(V \ concurrentSet S τ V).card ≤ 2*GP.gpConstant 6 GP.routeFactor*S.card^2 := by
  apply gp_bound _ cut span hk hn hm
  intro l hl
  obtain ⟨m,d⟩ := mem_sdiff.mp hl
  obtain ⟨H,⟨W⟩,e⟩ := tiles sub ord l m
  have h : 4 ≤ k^3+2 := by have := Nat.pow_le_pow_left hk 3;omega
  exact ⟨H,W,e.symm,fun c => d (mem_filter.mpr ⟨m,H.trim h,W.trim h,e.symm,c⟩)⟩

#print axioms Axes.trim
#print axioms four
#print axioms remainder
end
end OrchardAudit86.Weave
