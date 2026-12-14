import Orchard.MixedPrice
import Orchard.RimUpper
import Orchard.RestoreLines

/-!
# Exact mixed triples in the common bill

A pair of exterior partners can be used only at the third
point on its exact triple. Keeping the actual number of these
lines also gives a bound for the restoration argument.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard
open OrchardPlane (Form)
open RealRows Restoration

variable {S I : Finset Point} {F : Form ℝ}

theorem RealRows.pairedOff_twos (S I : Finset Point) :
    (∑ p ∈ I, ((pairedOff S I p).card : ℤ)) ≤ 2 * (twos S (S \ I)).card := by
  let W := S \ I
  let Z := twos S W
  let f : (Σ _ : Point, Point) → (Σ _ : Set Point, Point) :=
    fun z => ⟨line z.1 z.2,z.2⟩
  have hc : (I.sigma (pairedOff S I)).card ≤
      (Z.sigma (fun l => pointsOn (S ∩ W) l)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_sigma.mp h
      change p ∈ I at hp
      change q ∈ pairedOff S I p at hq
      obtain ⟨hq,r,hr,he⟩ := mem_filter.mp hq
      have hq' : q ∈ pointsOn (S ∩ W) (line p q) :=
        mem_pointsOn.mpr ⟨mem_inter.mpr ⟨he.q_mem,hq⟩,right_mem_line _ _⟩
      have hr' : r ∈ pointsOn (S ∩ W) (line p q) :=
        mem_pointsOn.mpr ⟨mem_inter.mpr ⟨he.r_mem,hr⟩,he.col⟩
      refine mem_sigma.mpr ⟨mem_filter.mpr
        ⟨mem_tripleLines.mpr ⟨⟨p,q,he.pq,rfl⟩,he.card⟩,?_⟩,hq'⟩
      change (pointsOn (S ∩ W) (line p q)).card = 2
      have hu : pointsOn (S ∩ W) (line p q) = {q,r} := by
        apply Subset.antisymm _ (insert_subset hq' (singleton_subset_iff.mpr hr'))
        intro t ht
        obtain ⟨ht,hl⟩ := mem_pointsOn.mp ht
        obtain ⟨hs,hw⟩ := mem_inter.mp ht
        have hne : t ≠ p := by rintro rfl; exact (mem_sdiff.mp hw).2 hp
        rw [mem_insert,mem_singleton]
        exact ((he.mem_iff hs).mp hl).resolve_left hne
      simp [hu,he.qr]
    · rintro ⟨p,q⟩ h₁ ⟨t,u⟩ h₂ h
      obtain ⟨hp,hq⟩ := mem_sigma.mp h₁
      obtain ⟨ht,hu⟩ := mem_sigma.mp h₂
      change q ∈ pairedOff S I p at hq
      change u ∈ pairedOff S I t at hu
      change t ∈ I at ht
      obtain ⟨hq,r,hr,he⟩ := mem_filter.mp hq
      obtain ⟨_,v,_,hg⟩ := mem_filter.mp hu
      have hqu : q = u := congrArg (fun z : Σ _ : Set Point, Point => z.2) h
      have hline : line p q = line t u := congrArg Sigma.fst h
      have hl : t ∈ line p q := by rw [hline]; exact left_mem_line _ _
      have htp : t = p := ((he.mem_iff hg.p_mem).mp hl).resolve_right (by
        rintro (rfl|rfl)
        · exact (mem_sdiff.mp hq).2 ht
        · exact (mem_sdiff.mp hr).2 ht)
      rw [htp,hqu]
  rw [card_sigma,card_sigma] at hc
  have hz : (∑ l ∈ Z, (pointsOn (S ∩ W) l).card) = Z.card * 2 := by
    calc
      _ = ∑ _l ∈ Z, (2:ℕ) := by
        apply sum_congr rfl
        intro l hl
        exact (mem_filter.mp hl).2
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [hz] at hc
  rw [← Nat.cast_sum]
  change _ ≤ 2 * (Z.card:ℤ)
  omega

theorem Violates.paired_round (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 12 ≤ S.card) :
    let m := ((smoothSet S F).card : ℤ)
    let k := ((S \ smoothSet S F).card : ℤ)
    ((8*m+8)/9)*k + m * min (m-1) (k+8) - k*(k-1) ≤ 90 * (defects S : ℤ) - 288 := by
  obtain ⟨c,_,hc⟩ := hv.rim_charge hn
  have := c.system.paired_price c.paths hf hl
  dsimp only at *
  omega

theorem Violates.paired_smooth (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 12 ≤ S.card) (hm : ((S \ smoothSet S F).card : ℤ) + 9 ≤ (smoothSet S F).card) :
    let m := ((smoothSet S F).card : ℤ)
    let k := ((S \ smoothSet S F).card : ℤ)
    8*m*k + 9*m*(k+8) - 9*2*(twos S (S \ smoothSet S F)).card ≤ 9*(90*(S.card : ℤ)-648) := by
  intro m k
  obtain ⟨c,_,hc⟩ := hv.rim_charge hn
  have hd : (defects S : ℤ) ≤ (S.card : ℤ) - 4 := by
    have := hv.budget
    split_ifs at * <;> omega
  have he := c.system.paired_price_exact c.paths hf hl
  have ht := pairedOff_twos S (smoothSet S F)
  have hk : 8*m*k ≤ 9*(((8*m+8)/9)*k) := by
    rw [← mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by unfold k; omega)
  dsimp only at he
  rw [min_eq_right (by omega)] at he
  have hb : OrchardLosses.total c.system.pivots OrchardTail.Pivot.charge ≤ 90*(S.card : ℤ)-648 :=
    by omega
  unfold m k at *
  linarith only [he,ht,hk,hb]

end Orchard

#print axioms Orchard.RealRows.pairedOff_twos
#print axioms Orchard.Violates.paired_round
#print axioms Orchard.Violates.paired_smooth
