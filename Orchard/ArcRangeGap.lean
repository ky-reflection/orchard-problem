import Orchard.ArcRangeSpectrum

/-!
# A short certificate for the angular reduction

The loss interval is symmetric about the vertex of the quadratic.
For the remote points the product is bounded below by its value at
two. These two tests replace the full translation and omission scans.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (f)

variable {w : Frame}

def basic (w : Frame) : Prop :=
  1 ≤ w.k ∧ 59 ≤ w.m-1 ∧ w.c ≤ w.b ∧ 2*w.b < w.H ∧
  0 < w.r ∧ w.r < 3*(w.m-1) ∧ 18*w.b*w.b < w.r*w.r ∧
  2 < w.a ∧ w.k+4 ≤ w.M ∧ w.M < w.H ∧ w.H ≤ w.m ∧
  w.ep < w.parity w.d ∧ 0 ≤ w.sMax ∧ 2*w.sMax < w.a ∧
  w.D < (w.m-w.sMax)*(w.m-2*w.sMax) ∧
  w.H=w.m+2*w.c-w.M ∧ w.G < (w.M+1-2*w.c)*(w.m-w.M-1) ∧
  f w.n < 2*(w.m-4-w.k) ∧ ends w 0 ∧ ends w 1

instance (w : Frame) : Decidable (basic w) := by unfold basic; infer_instance

theorem gap (hH : w.H=w.m+2*w.c-w.M)
    (hg : w.G < (w.M+1-2*w.c)*(w.m-w.M-1))
    (x : Int) (hx : (x-2*w.c)*(w.m-x) ≤ w.G) : x ≤ w.M ∨ w.H ≤ x := by
  by_cases hl : x ≤ w.M
  · exact Or.inl hl
  by_cases hu : w.H ≤ x
  · exact Or.inr hu
  have ht := Int.mul_nonneg (show 0 ≤ x-w.M-1 by omega)
      (show 0 ≤ w.m+2*w.c-w.M-1-x by omega)
  have eq : (x-2*w.c)*(w.m-x) =
      (w.M+1-2*w.c)*(w.m-w.M-1)+(x-w.M-1)*(w.m+2*w.c-w.M-1-x) := by grind
  omega

theorem ready (h : basic w) : w.Ready := by
  obtain ⟨hk,hu,hc,hb,hr,hr',ha,ha',hk',hM,hH,hd,hs,hs',hD,he,hg,hf,h₀,h₁⟩ := h
  have he' : w.a = w.m-w.M := rfl
  refine ⟨hk,hu,hc,hb,hr,hr',Or.inl ha,ha',hM,hH,hs,by omega,hD,gap he hg,?_,?_,?_,?_,
    marked hk (by omega) hr' h₀ h₁⟩
  · intro s hh
    apply (Int.le_ediv_iff_mul_le (Int.sub_pos_of_lt hd)).2
    grind
  · intro y h₂ hy
    have ht := Int.mul_nonneg (show 0 ≤ y-2 by omega)
      (show 0 ≤ w.m-2*y-4-w.k by omega)
    have eq : y*(w.m-2*y-w.k) = 2*(w.m-4-w.k)+(y-2)*(w.m-2*y-4-w.k) := by grind
    omega
  · intro s _ hh
    exact Or.inl (by omega)
  · intro s j _ hh hj _
    omega

end Orchard.ArcRange

#print axioms Orchard.ArcRange.gap
#print axioms Orchard.ArcRange.ready
