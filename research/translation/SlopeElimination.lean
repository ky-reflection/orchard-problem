import research.translation.SlopeJet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Elim

open MvPolynomial Filter Topology
variable {v z : ℝ → ℝ} {t : ℝ} {A : Bi}

theorem derivative_fit (h : Fits 4 A) (i : Bool) : Fits 4 (pderiv i A) := by
  by_cases n : pderiv i A = 0
  · intro b; rw [n,degreeOf_zero]; decide
  exact (drop h n).1

def tracks (v z : ℝ → ℝ) (t : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ HasDerivAt v r t ∧ z t = PencilProfile.ratio 1 r

theorem symmetric_ratio {u r : ℝ} (nu : u ≠ 0) (hr : 0 < r) :
    (u^2+u*(u*r)+(u*r)^2)^3 ≠ 0 ∧
    (u-u*r)^2*((u+2*(u*r))*(2*u+u*r))^2 =
      PencilProfile.ratio 1 r * (u^2+u*(u*r)+(u*r)^2)^3 := by
  rw [show u^2+u*(u*r)+(u*r)^2 = u^2*(1^2+1*r+r^2) by ring]
  constructor
  · positivity
  unfold PencilProfile.ratio
  have n : (1:ℝ)^2+1*r+r^2 ≠ 0 := by positivity
  rw [mul_pow (u^2),← mul_assoc _ ((u^2)^3),mul_right_comm _ ((u^2)^3),div_mul_cancel₀ _ (pow_ne_zero _ n)]
  ring

theorem regular {i : Bool} (ne : eval (xy t (v t)) (pderiv i A) ≠ 0)
    (van : ∀ᶠ u in 𝓝 t, eval (xy u (v u)) A = 0) (tr : tracks v z t) :
    let w := xy t (v t)
    let a := pderiv true A
    let b := -pderiv false A
    eval w (bot a b) ≠ 0 ∧ eval w (top a b) = z t * eval w (bot a b) := by
  obtain ⟨r,pos,d,hz⟩ := tr
  have e := (chain d A).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq van)
  have n : eval (xy t (v t)) (pderiv true A) ≠ 0 := by
    intro h
    rw [h,zero_mul,add_zero] at e
    cases i
    · exact ne e
    exact ne h
  have neg : -eval (xy t (v t)) (pderiv false A) =
      eval (xy t (v t)) (pderiv true A)*r := by linarith only [e]
  simp only [bot,top,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,hz,neg]
  exact symmetric_ratio n pos

theorem test_cont (c : Small → ℝ) (hz : ContinuousAt z t) :
    ContinuousAt (fun u => test c u (z u)) t := by
  simp only [test_eq]
  fun_prop

/-- Singular points require no division. Where the current test
is nonzero the chosen partial vanishes on an open neighbourhood. -/
theorem tests (fit : Fits 4 A) (ne : A ≠ 0) (v z : ℝ → ℝ) :
    ∃ T : Finset (Small → ℝ), T.card ≤ rank A ∧ (∀ c ∈ T, ∃ i, c i ≠ 0) ∧
      ∀ t, ContinuousAt z t → (∀ᶠ u in 𝓝 t, tracks v z u) →
      (∀ᶠ u in 𝓝 t, eval (xy u (v u)) A = 0) →
      ∃ c ∈ T, test c t (z t) = 0 := by
  induction m : rank A using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases ex : ∃ w, eval w A = 0
    case neg =>
      exact ⟨∅,by simp,by simp,fun t _ _ a => (ex ⟨_,a.self_of_nhds⟩).elim⟩
    obtain ⟨w,hw⟩ := ex
    obtain ⟨i,n⟩ := some_partial ne hw
    obtain ⟨f,l⟩ := drop fit n
    obtain ⟨T,len,nn,h⟩ := ih _ (l.trans_eq m) f n rfl
    have d : Fits 4 (-pderiv false A) := fun k => by
      rw [degreeOf_neg]; exact derivative_fit fit _ _
    obtain ⟨hh,hd⟩ := bounds (derivative_fit fit true) d
    obtain ⟨c,nc,k⟩ := consequence fit ne hh hd
    refine ⟨insert c T,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|e
      · exact nc
      exact nn _ e
    intro t hz tr van
    by_cases zero : test c t (z t) = 0
    · exact ⟨c,mem_insert_self _ _,zero⟩
    have ev : ∀ᶠ u in 𝓝 t, eval (xy u (v u)) (pderiv i A) = 0 := by
      filter_upwards [tr,van.eventually_nhds,(test_cont c hz).eventually_ne zero] with u a b e
      by_contra bad
      obtain ⟨d',e'⟩ := regular bad b a
      change test c u (z u) ≠ 0 at e
      exact e (k (xy u (v u)) (z u) b.self_of_nhds d' e')
    obtain ⟨q,hq,eq⟩ := h t hz tr ev
    exact ⟨q,mem_insert_of_mem hq,eq⟩

end Orchard.RealRows.TheoremC.Spectrum.Elim
