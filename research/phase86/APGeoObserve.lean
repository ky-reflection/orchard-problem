import research.phase86.APGeoIncidence
/-! From original columns to the germ tested by the integer theorem. -/
open Finset Orchard
namespace OrchardAudit86.APGeo
open PoleStep Anchor
open scoped Classical
noncomputable section

/-- A pair of original neighbors of q as seen from p. The coordinates
of the neighbors on the varying axis are arbitrary real parameters. -/
structure Fan (S : Finset Point) (τ : ℝ) (F : Frame S) (s : Bool) (t : ℝ)
    (p q : Point) where
  hp : p ∈ S
  hq : q ∈ S.erase p
  eq : F.lab q = slot s t
  l : Point
  r : Point
  tl : ℝ
  tr : ℝ
  hl : l ∈ S.erase p
  hr : r ∈ S.erase p
  el : F.lab l = slot s tl
  er : F.lab r = slot s tr
  ne : tl ≠ tr
  gl : Neighbors (columns S τ p) (slope τ p q) (slope τ p l)
  gr : Neighbors (columns S τ p) (slope τ p q) (slope τ p r)

/-- A first ring of an observed grid. Slot values are supplied by actual
homogeneous labels, not by a sign choice for the recovered axes. -/
structure RingData (S : Finset Point) (τ : ℝ) (F : Frame S) (x y : ℝ) where
  p : Point
  q : Point
  fx : Fan S τ F true x q p
  fy : Fan S τ F false y p q
  m : Point
  lower : Point
  upper : Point
  h₀ : m ∈ S
  h₁ : lower ∈ S
  h₂ : upper ∈ S
  center : hits (F.lab m) x y
  opposite : hits (F.lab m) fx.tr fy.tl
  low₁ : hits (F.lab lower) fx.tl y
  low₂ : hits (F.lab lower) x fy.tl
  high₁ : hits (F.lab upper) fx.tr y
  high₂ : hits (F.lab upper) x fy.tr

variable {S : Finset Point} {τ : ℝ} {F : Frame S}
    {s : Bool} {x y t b : ℝ} {p q : Point}

namespace Fan
variable (f : Fan S τ F s t p q)

theorem at_left (cut : Cut S τ) (ep : F.lab p = slot (!s) b) :
    Neighbors (F.values s) t f.tl :=
  original_order cut f.hp ep f.hq f.hl f.eq f.el f.gl

theorem at_right (cut : Cut S τ) (ep : F.lab p = slot (!s) b) :
    Neighbors (F.values s) t f.tr :=
  original_order cut f.hp ep f.hq f.hr f.eq f.er f.gr

include f in
theorem neighbors (cut : Cut S τ) (ep : F.lab p = slot (!s) b)
    (h : UnitAt (F.values s) t) :
    ∃ l ∈ S.erase p, ∃ r ∈ S.erase p, l ≠ r ∧ q ≠ l ∧ q ≠ r ∧
      F.lab l = slot s (t-1) ∧ F.lab r = slot s (t+1) ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p l) ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p r) := by
  have lr : f.l ≠ f.r := by
    intro e
    have he := congrArg Label.c (f.el.symm.trans ((congrArg F.lab e).trans f.er))
    apply f.ne
    cases s <;> simp [slot,vert,horiz] at he <;> exact he
  have ql : q ≠ f.l := fun he => f.gl.2.2.1 (congrArg _ he)
  have qr : q ≠ f.r := fun he => f.gr.2.2.1 (congrArg _ he)
  rcases units h (f.at_left cut ep) (f.at_right cut ep) f.ne with ⟨a,b'⟩|⟨a,b'⟩
  · exact ⟨_,f.hl,_,f.hr,lr,ql,qr,a ▸ f.el,b' ▸ f.er,f.gl,f.gr⟩
  · exact ⟨_,f.hr,_,f.hl,lr.symm,qr,ql,b' ▸ f.er,a ▸ f.el,f.gr,f.gl⟩
end Fan

namespace RingData
variable (D : RingData S τ F x y)

def patch (cut : Cut S τ) : Patch F.labels x y where
  xl := D.fx.tl
  xr := D.fx.tr
  yl := D.fy.tl
  yr := D.fy.tr
  nxl := D.fx.at_left (b := y) cut D.fy.eq
  nxr := D.fx.at_right (b := y) cut D.fy.eq
  nyl := D.fy.at_left (b := x) cut D.fx.eq
  nyr := D.fy.at_right (b := x) cut D.fx.eq
  dx := D.fx.ne
  dy := D.fy.ne
  center := F.lab D.m
  lower := F.lab D.lower
  upper := F.lab D.upper
  m₀ := mem_image_of_mem _ D.h₀
  m₁ := mem_image_of_mem _ D.h₁
  m₂ := mem_image_of_mem _ D.h₂
  h₀ := D.center
  h₀' := D.opposite
  h₁ := D.low₁
  h₁' := D.low₂
  h₂ := D.high₁
  h₂' := D.high₂

theorem true_patch (cut : Cut S τ) (ht : line D.p D.q ∈ tripleLines S) :
    TruePatch (D.patch cut) :=
  F.recover_true D.fy.hp D.fx.hp D.h₀ D.fx.eq D.fy.eq ht D.center
    (D.patch cut).nxr.2.2.1 (D.patch cut).nyl.2.2.1 D.opposite

def hasOrbit : Prop :=
  F.lab D.m = diag (x+y) ∧
    ((F.lab D.lower = diag (x+y-1) ∧ F.lab D.upper = diag (x+y+1)) ∨
     (F.lab D.lower = diag (x+y+1) ∧ F.lab D.upper = diag (x+y-1)))

theorem germ_iff (cut : Cut S τ) : Germ (D.patch cut) ↔ D.hasOrbit := Iff.rfl

end RingData
#print axioms Fan.at_left
#print axioms Fan.at_right
#print axioms Fan.neighbors
#print axioms RingData.patch
#print axioms RingData.true_patch
#print axioms RingData.germ_iff
end
end OrchardAudit86.APGeo
