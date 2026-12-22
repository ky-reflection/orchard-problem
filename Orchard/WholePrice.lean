import Orchard.WholeStrips

/-!
# Splitting by the minimum price of a clean pivot

The number of strips at a cheapest clean pivot controls the
population on a cubic. The same minimum price also gives a
lower bound for the contributions from the clean points on
that cubic. Both estimates are used in the same system.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.System
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {C n t m a k : ℤ} {p : Point}

theorem whole_impossible (ht : 9 ≤ t) (hn : 0 < n) (hm : 0 ≤ m)
    (hs : 9*C*t*t ≤ 8*(t-1)*n + 9*m*t)
    (he : a+k = n) (ha : n < t*a) (hk : n < 6*k)
    (hu : 8*a*k + 9*m*a ≤ 9*C*n) : False := by
  have hk' : n < t*k := by
    have := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ k by omega)
    linarith
  subst n
  have h₁ := Int.mul_pos (sub_pos.mpr ha) (sub_pos.mpr hk')
  have h₂ := Int.mul_le_mul_of_nonneg_left ha.le
    (Int.mul_nonneg hm (show 0 ≤ t by omega))
  have h₃ := Int.mul_le_mul_of_nonneg_right hs hn.le
  have h₄ := Int.mul_le_mul_of_nonneg_left hu
    (Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t by omega))
  linarith only [h₁,h₂,h₃,h₄]

variable (c : System S)

theorem min_clean (hv : Violates S)
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) :
    ∃ p ∈ S, p ∉ highPoints S ∧ (c.pivot p).charge ≤ C ∧
      ∀ q ∈ S, q ∉ highPoints S → (c.pivot p).charge ≤ (c.pivot q).charge := by
  obtain ⟨r,hr,hh,hc⟩ := c.clean_pivot hv hb
  have ha : r ∈ S \ highPoints S := mem_sdiff.mpr ⟨hr,hh⟩
  obtain ⟨p,hp,hmin⟩ := (S \ highPoints S).exists_min_image
    (fun q => (c.pivot q).charge) ⟨r,ha⟩
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact ⟨p,hp,hn,(hmin r ha).trans hc,fun q hq hg => hmin q (mem_sdiff.mpr ⟨hq,hg⟩)⟩

theorem whole_step (hv : Violates S) (hc : c.Paths) (ht : 9 ≤ t)
    (hn : 8*t*t + 2*t + 8 < (S.card : ℤ)) (hs : 9*C*t*t ≤ 8*(t-1)*(S.card : ℤ) + 9*m*t)
    (hm : 0 ≤ m) (hp : p ∈ S) (hh : p ∉ highPoints S)
    (h₁ : m ≤ (c.pivot p).charge) (h₂ : (c.pivot p).charge < 8*(t+1))
    (h₃ : (c.pivot p).charge ≤ C)
    (hmin : ∀ q ∈ S, q ∉ highPoints S → (c.pivot p).charge ≤ (c.pivot q).charge)
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card)) : False := by
  obtain ⟨F,hf,hl,ha⟩ := c.whole_cubic hv hc ht hn hp hh h₂
  have hn' : 120 ≤ S.card := by
    have := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ t by omega)
    linarith
  have he := zero_add_off S F
  have hk := quarter_complement hv hn' hf hl
  have hu := c.interior_exterior hf hl hm (h₁.trans h₃)
    (fun q hq h => h₁.trans (hmin q hq h)) hb
  exact whole_impossible ht (by omega) hm hs (by omega) ha (by omega) hu

theorem whole_price (hv : Violates S) (hc : c.Paths) (_ht : 9 ≤ t)
    (hn : 8*t*t + 2*t + 8 < (S.card : ℤ))
    (hb : total c.pivots Pivot.charge ≤ C * ((S.card : ℤ) - (highPoints S).card))
    (h : ∀ r : ℤ, 0 ≤ r → r ≤ C → ∃ u : ℤ, 9 ≤ u ∧ u ≤ t ∧ r < 8*(u+1) ∧
      9*C*u*u ≤ 8*(u-1)*(S.card : ℤ) + 9*r*u) : False := by
  obtain ⟨p,hp,hh,hcheap,hmin⟩ := c.min_clean hv hb
  obtain ⟨u,hu,hu',hr,hs⟩ := h _ (c.charge_nonneg p) hcheap
  have hn' : 8*u*u + 2*u + 8 < (S.card : ℤ) := by
    have hh := Int.mul_nonneg (show 0 ≤ t-u by omega) (show 0 ≤ t+u by omega)
    linarith
  exact c.whole_step hv hc hu hn' hs (c.charge_nonneg p) hp hh (le_refl _) hr hcheap hmin hb

end Orchard.RealRows.System

#print axioms Orchard.RealRows.System.whole_impossible
#print axioms Orchard.RealRows.System.min_clean
#print axioms Orchard.RealRows.System.whole_step
#print axioms Orchard.RealRows.System.whole_price
