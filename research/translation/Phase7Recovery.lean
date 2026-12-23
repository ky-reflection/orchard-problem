import research.translation.CanonicalModel
import Mathlib.Topology.Algebra.Order.Field

/-! Recovery from a small cubic trace. No power-law bound on defects is required. -/
noncomputable section
open scoped Classical
open Finset Filter Topology

namespace Orchard.RealRows.TheoremC
open ProjectiveCubic

variable {S : Finset Point}

/-- The product bound rules out two sides of size at least 102b. -/
theorem small_exterior {s r b : ℕ} (hb : 1 ≤ b) (hn : 30000*b ≤ s+r)
    (hs : 102*b ≤ s) (h : 8*s*r ≤ 810*b*(s+r)) : r < 102*b := by
  by_contra! hr
  have hp := mul_nonneg (show 0 ≤ (s:ℤ) - 102*b by omega)
    (show 0 ≤ (r:ℤ) - 102*b by omega)
  have hd := mul_le_mul_of_nonneg_left
    (show 30000*(b:ℤ) ≤ s+r by omega) (Int.natCast_nonneg b)
  have h' : 8*(s:ℤ)*r ≤ 810*b*(s+r) := by exact_mod_cast h
  nlinarith only [hp,hd,h',show 1 ≤ (b:ℤ) by omega]

def CubicSeed (S : Finset Point) : Prop :=
  ∃ C : Curve, 102 * budget S ≤ (zeroSet S C.F).card

theorem recover_of_seed (hn : 30000 * budget S ≤ S.card) (seed : CubicSeed S) :
    Conclusion S := by
  have hb : 1 ≤ budget S := le_max_left _ _
  have hd := (ceiling (show 0 < S.card by omega) hb).mp le_rfl
  obtain ⟨c,hc⟩ := input hb hd hn
  obtain ⟨C,hs⟩ := seed
  have hp : 8 * (zeroSet S C.F).card * (offSet S C.F).card ≤
      810 * budget S * S.card := by
    have hd' : (defects S : ℤ) ≤ (budget S : ℤ) * S.card := by exact_mod_cast hd
    have hp' : 8 * ((zeroSet S C.F).card : ℤ) * (offSet S C.F).card ≤
        810 * (budget S : ℤ) * S.card := by
      linarith only [hd', hc.charge, c.system.exterior_product C.full C.noLine]
    exact_mod_cast hp'
  have eq := zero_add_off S C.F
  have ho := small_exterior hb (hn.trans_eq eq.symm) hs (by rw [eq]; exact hp)
  exact recover hc hn ⟨C,by omega⟩

/-- The reduction also goes backwards, including for a parent with points at infinity. -/
theorem conclusion_iff_seed (hn : 30000 * budget S ≤ S.card) :
    Conclusion S ↔ CubicSeed S := by
  refine ⟨?_,recover_of_seed hn⟩
  rintro ⟨H,⟨C,o,B,_,_,rfl⟩,he⟩
  refine ⟨C,?_⟩
  have sub : smoothSet S C.F ⊆ zeroSet S C.F := by
    intro x hx
    obtain ⟨m,h,_⟩ := mem_smoothSet.mp hx
    exact mem_zeroSet.mpr ⟨m,h⟩
  have := card_le_card ((retained_smooth S B).trans sub)
  have := outside_count S (B.image Pt.rep)
  change edits S (B.image Pt.rep) ≤ _ at he
  rw [edits_eq] at he
  omega

theorem size_of_small_ratio (hn : 30000 ≤ S.card)
    (hd : 60000 * defects S ≤ S.card ^ 2) : 30000 * budget S ≤ S.card := by
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 30000),
    ceiling (by omega) (by omega)]
  have hm := Nat.mul_le_mul_right S.card (show S.card ≤ 60000*(S.card/30000) by omega)
  nlinarith only [hd,hm]

theorem eventual_reduction {P : ℕ → Finset Point}
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => (defects (P i) : ℝ) / (P i).card ^ 2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Conclusion (P i) ↔ CubicSeed (P i) := by
  filter_upwards [hn.eventually (eventually_ge_atTop 30000),
    hd.eventually (gt_mem_nhds (show (0:ℝ) < 1/60000 by norm_num))] with i n d
  apply conclusion_iff_seed
  apply size_of_small_ratio n
  have pos : 0 < ((P i).card : ℝ) := by exact_mod_cast (show 0 < (P i).card by omega)
  have d' := (div_lt_div_iff₀ (pow_pos pos 2) (by norm_num : (0:ℝ) < 60000)).mp d
  rw [one_mul,mul_comm] at d'
  exact_mod_cast d'.le

#print axioms recover_of_seed
#print axioms conclusion_iff_seed
#print axioms eventual_reduction
end Orchard.RealRows.TheoremC
