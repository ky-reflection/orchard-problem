import Orchard.StarGroup
import Orchard.CubicFinite
import Orchard.Torsion

/-!
# At most four points with a prescribed tangent residual

Move a finite fibre off infinity by a single chord involution.
Mediality preserves coincidence of residuals. A quadratic polar bounds
the resulting fibre by six, and elementary doubling improves six to four.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

variable {C : Curve}

/-- One involution puts every point of a prescribed finite set in the
    affine chart of the original equation. -/
theorem simultaneously_affine (T : Finset (Pt C)) :
    ∃ p : Pt C, ∀ q ∈ T, (star p q).rep.z = 1 := by
  let _ := infinite_points C
  let I := (finite_infinity C).toFinset
  let B := (T ×ˢ I).image fun z => star z.1 z.2
  obtain ⟨p,hp⟩ := B.exists_notMem
  refine ⟨p, ?_⟩
  intro q hq
  by_contra h
  have hi : star p q ∈ I := (finite_infinity C).mem_toFinset.mpr h
  exact hp (mem_image.mpr ⟨(q,star p q),mem_product.mpr ⟨hq,hi⟩,
    by change star q (star p q) = p; rw [star_comm p q, star_star]⟩)

theorem doubles_le_six (hm : Medial C) (r : Pt C) (T : Finset (Pt C))
    (ht : ∀ x ∈ T, star x x = r) : T.card ≤ 6 := by
  obtain ⟨p, hp⟩ := simultaneously_affine T
  rw [← card_image_of_injective T (star_injective p)]
  apply doubles_affine_le_six (star (star p p) r)
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact hp q hq
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    rw [hm p q p q, ht q hq]

theorem twice_le_four (o : Pt C) (hm : Medial C) (T : Finset (Pt C)) (t : Pt C) :
    letI := asGroup o hm
    (T.filter fun x => (2 : ℕ) • x = t).card ≤ 4 := by
  let _ := asGroup o hm
  apply double_fibre_four
  intro U hU
  apply doubles_le_six hm (star o 0)
  exact fun x hx => (twice_iff o hm x 0).mp (hU x hx)

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.simultaneously_affine
#print axioms Orchard.ProjectiveCubic.doubles_le_six
#print axioms Orchard.ProjectiveCubic.twice_le_four
