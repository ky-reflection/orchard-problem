import triples.orchard_fibre

/-!
# Two endpoint checks for the angular spectrum

More exterior marks increase both the allowed failure count and the
lower bound on the group order. With the internal defects bounded by
twice the global defect count, the resulting margin is a concave
quadratic in the number of marked directions.
-/

namespace Orchard.ArcRange

open OrchardFibre
open OrchardDeepCut (f)

variable {w : Frame} {u k B a b r g t : Int}

def margin (u k r g t B : Int) : Int :=
  (3*u-r)*u*(5*B-t-u*k)-3*(u+B+g)*(5*B-t)

theorem concavity (ha : 0 ≤ margin u k r g t a) (hb : 0 ≤ margin u k r g t b)
    (hl : a ≤ B) (hu : B ≤ b) : 0 ≤ margin u k r g t B := by
  by_cases he : a = b
  · rw [show B = a by omega]
    exact ha
  have eq : (b-a)*margin u k r g t B =
      (b-B)*margin u k r g t a+(B-a)*margin u k r g t b+15*(b-a)*(b-B)*(B-a) := by
    unfold margin
    grind
  apply Int.nonneg_of_mul_nonneg_left _ (show 0 < b-a by omega)
  rw [Int.mul_comm,eq]
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) ha) (Int.mul_nonneg (by omega) hb))
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))

def ends (w : Frame) (y : Int) : Prop :=
  let u := w.m-y
  let F := margin u w.k w.r (2*f w.n) (w.allowance*w.k)
  u*w.k < 5*w.lower y-w.allowance*w.k ∧ 0 ≤ F (w.lower y) ∧ 0 ≤ F (w.upper y)

instance (w : Frame) (y : Int) : Decidable (ends w y) := by
  unfold ends
  dsimp only
  infer_instance

theorem marked (hk : 1 ≤ w.k) (hm : w.k+2 ≤ w.m) (hr : w.r < 3*(w.m-1))
    (ha : ends w 0) (hb : ends w 1) : w.Spectrum := by
  intro y h B D' hm'
  obtain ⟨⟨hy,hy'⟩,hcap,⟨T,hB,hg⟩,⟨X,g,hg₀,hg₁,_,hX,hx,hD⟩⟩ := hm'
  have hX' := Int.mul_nonneg hy (show 0 ≤ w.m-2*y-w.k by omega)
  have he : ends w y := by
    rcases (show y=0 ∨ y=1 by omega) with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨ht,h₀,h₁⟩ := he
  have hl : w.lower y+f w.n ≤ B+X := by
    unfold Frame.lower
    grind
  have hq : w.lower y ≤ B := by omega
  have hu : 5*B-w.allowance*w.k ≤ h*w.k := by
    have := w.project hg
    rw [hB]
    grind
  have hp := concavity h₀ h₁ hq hcap
  unfold margin at hp
  exact Frame.transfer (by omega) hk (Int.mul_nonneg (by omega) (by omega))
    (by omega) hu (show D' ≤ w.m-y+B+2*f w.n by omega) (by omega)

end Orchard.ArcRange

#print axioms Orchard.ArcRange.concavity
#print axioms Orchard.ArcRange.marked
