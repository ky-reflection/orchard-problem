import Orchard.ArcRangeGap

/-!
# Excluding an angular pattern by the sizes of the named fibres

Only the minimum endpoint excess q is enumerated. The charge gives a
monotone upper bound on the number of omissions at each q. At that
bound, the minimum size of the opposite endpoint alone rules out
both locations of the common partner label.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (numbers belongs)

variable {w : Frame} {s q : Int}

def width (w : Frame) : Int := w.a-2*w.sMax

def lastQ (w : Frame) : Int := min (w.d-1) ((w.G-w.m*w.ep)/width w+w.ep)

def lastS (w : Frame) (q : Int) : Int :=
  min w.sMax ((w.G-w.m*w.ep-width w*(w.parity q-w.ep))/(w.parity (w.z q)-w.ep))

def fits (w : Frame) (q : Int) : Bool :=
  let s := lastS w q
  decide (s < w.common s q ∧ w.c+q+s < w.size s q)

def check (w : Frame) : Bool :=
  decide (basic w) && (numbers 0 (lastQ w)).all (fits w)

theorem limits (h : basic w) (hs : 0 ≤ s) (ht : s ≤ w.sMax)
    (hq : 0 ≤ q) (hq' : q < w.d) (hc : w.charge s q ≤ w.G) :
    q ≤ lastQ w ∧ s ≤ lastS w q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd,_,hwidth,_⟩ := h
  have hw : 0 < width w := by unfold width; omega
  have h₁ : w.ep ≤ w.parity q := by
    unfold Frame.parity Frame.ep
    split <;> omega
  have h₂ : q ≤ w.parity q := by unfold Frame.parity; omega
  have h₃ : w.d ≤ w.z q := by
    unfold Frame.z
    dsimp only
    omega
  have h₄ : w.ep < w.parity (w.z q) := by
    unfold Frame.parity at hd ⊢
    omega
  have h₅ : width w ≤ w.initial s := by unfold width Frame.initial; omega
  have h₆ := Int.mul_nonneg (show 0 ≤ w.initial s-width w by omega)
    (show 0 ≤ w.parity q-w.ep by omega)
  have h₇ : s*(w.parity (w.z q)-w.ep) ≤ w.G-w.m*w.ep-width w*(w.parity q-w.ep) := by
    unfold Frame.charge at hc
    grind
  have h₈ := Int.mul_nonneg hs (Int.sub_nonneg.mpr (Int.le_of_lt h₄))
  have h₉ := Int.mul_le_mul_of_nonneg_left h₂ (Int.le_of_lt hw)
  have hQ : q-w.ep ≤ (w.G-w.m*w.ep)/width w := by
    apply (Int.le_ediv_iff_mul_le hw).2
    grind
  have hS := (Int.le_ediv_iff_mul_le (Int.sub_pos_of_lt h₄)).2 h₇
  unfold lastQ lastS
  omega

theorem exclude (h : check w = true) : ¬ w.Pattern := by
  intro hp
  obtain ⟨hb,hq⟩ := Bool.and_eq_true_iff.mp h
  have ha := of_decide_eq_true hb
  obtain ⟨s,q,hs,hs',hq₀,hq₁,hc,hd⟩ := hp (ready ha)
  obtain ⟨hQ,hS⟩ := limits ha hs hs' hq₀ hq₁ hc
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true (List.all_eq_true.mp hq q (belongs hq₀ hQ))
  have hu : s < w.common s q := by unfold Frame.common at h₀ ⊢; omega
  have hv : w.c+q+s < w.size s q := by
    unfold Frame.size Frame.initial Frame.common at h₁ ⊢
    omega
  rcases hd hu with ⟨A,B,u,_,hB,hAB,_,hu',hl,_⟩ | ⟨A,B,T,hA,hB,hT,hAB,_⟩
  · omega
  unfold Frame.common at hT
  omega

end Orchard.ArcRange

#print axioms Orchard.ArcRange.limits
#print axioms Orchard.ArcRange.exclude
