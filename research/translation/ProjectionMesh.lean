import research.translation.ProjectionRigidity
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open RealRows.TheoremC.Spectrum.Elim
open Set Topology
variable {x : ℝ → Pt K} {a b : ℝ} {B : Finset (Pt K)} {A : Bi} {u v w : ℝ → ℝ}

variable {δ t : ℝ}

theorem Branch.integer (branch : p.Branch w a b) (cl : GridClosed B)
    (hs : GridScale B δ) (l : p.Marked B a) (r : p.Marked B b) (lt : a < b)
    (uc : ContinuousOn u (Icc a b))
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (p.motion w t) t) :
    ∃ i : ℤ, |i| ≤ (B.card:ℤ)+1 ∧ u b-u a = i*δ := by
  obtain ⟨y,m,n,_,arc⟩ := branch.lift cl l r lt
  let k := (innerSites B y a b).card
  have bound : k ≤ B.card := Finset.card_filter_le _ _
  by_cases neg : ∃ t ∈ Ioo a b, p.motion w t < 0
  · obtain ⟨t,ht,hn⟩ := neg
    have sign (z) (hz : z ∈ Ioo a b) : p.motion w z < 0 := by
      by_contra! h
      obtain ⟨q,hq,e⟩ := isPreconnected_Ioo.intermediate_value ht hz branch.motion_cont ⟨hn.le,h⟩
      exact p.speed_ne (branch.simple _ hq) e
    have e := arc.length_neg uc du sign lt hs m n
    refine ⟨-((k:ℤ)+1),by rw [abs_neg,abs_of_nonneg (by omega : 0 ≤ (k:ℤ)+1)]; omega,?_⟩
    push_cast
    unfold k
    linarith only [e]
  have pos (z) (hz : z ∈ Ioo a b) : 0 < p.motion w z :=
    lt_of_le_of_ne (le_of_not_gt fun h => neg ⟨z,hz,h⟩) (p.speed_ne (branch.simple _ hz)).symm
  have e := arc.length_pos ⟨uc,du,pos⟩ lt hs m n
  exact ⟨(k:ℤ)+1,by rw [abs_of_nonneg (by omega : 0 ≤ (k:ℤ)+1)]; omega,by push_cast; exact e⟩

theorem Branch.grid (branch : p.Branch w a b) (cl : GridClosed B)
    (hs : GridScale B δ) (l : p.Marked B a) (r : p.Marked B t) (ht : t ∈ Icc a b)
    (uc : ContinuousOn u (Icc a b))
    (du : ∀ z ∈ Ioo a b, HasDerivAt u (p.motion w z) z) :
    ∃ i : ℤ, |i| ≤ (B.card:ℤ)+1 ∧ (B.card+1:ℝ)*((u t-u a)/((B.card+1:ℝ)*δ)) = i := by
  rcases ht.1.eq_or_lt with eq|lt
  · exact ⟨0,by rw [abs_zero]; omega,by rw [eq]; simp⟩
  have sub := Icc_subset_Icc (le_refl a) ht.2
  have rest := Ioo_subset_Ioo (le_refl a) ht.2
  have br : p.Branch w a t := ⟨branch.cont.mono sub,fun _ hz => branch.zero _ (sub hz),
    fun _ hz => branch.simple _ (rest hz)⟩
  obtain ⟨i,h,e⟩ := br.integer cl hs l r lt (uc.mono sub) (fun _ hz => du _ (rest hz))
  refine ⟨i,h,?_⟩
  rw [e]
  have d := hs.1
  field_simp

/-- All marked directions use the same denominator in both coordinates.
Signed numerators permit either orientation of the pencil. -/
theorem Joined.grid (j : p.Joined B a b) (cl : GridClosed B) :
    ∃ (u v : ℝ → ℝ) (δ : ℝ), GridScale B δ ∧
      ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (p.motion p.profile.lower t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt v (p.motion p.profile.upper t) t) ∧
      ∀ t ∈ Icc a b, p.Marked B t →
        ∃ i k : ℤ, |i| ≤ (B.card:ℤ)+1 ∧ |k| ≤ (B.card:ℤ)+1 ∧
          (B.card+1:ℝ)*((u t-u a)/((B.card+1:ℝ)*δ)) = i ∧
          (B.card+1:ℝ)*((v t-v a)/((B.card+1:ℝ)*δ)) = k := by
  obtain ⟨u,v,c,e,d,f⟩ := j.coordinates_exist cl
  obtain ⟨δ,hs⟩ := cl.scale
  refine ⟨u,v,δ,hs,c,e,d,f,?_⟩
  intro t ht m
  obtain ⟨i,hi,ui⟩ := j.lower.grid cl hs j.left m ht c d
  obtain ⟨k,hk,vk⟩ := j.upper.grid cl hs j.left m ht e f
  exact ⟨i,k,hi,hk,ui,vk⟩
#print axioms Joined.grid

end Orchard.ProjectiveCubic.PencilAxes
