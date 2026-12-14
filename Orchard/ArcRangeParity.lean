import Orchard.MixedSmooth

/-!
# Parity at each pivot of an eight-unit cover

A union of complete sets of partners remains paired, even when two
strips overlap. At a fixed pivot, uncovered partners therefore have
the parity of n-1. The extra term for an interior pivot counts both
partners of each exact triple with two exterior originals.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S I : Finset Point} {p : Point} {F : Form ℝ}

namespace RealRows

theorem mates_even (S : Finset Point) (p : Point) (I : Finset Point)
    (h : ∀ q ∈ I, ∃ r ∈ I, Regular S p q r) : I.card % 2 = 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨q,hq⟩ := hn
      obtain ⟨r,hr,he⟩ := h q hq
      have hr' : r ∈ I.erase q := mem_erase.mpr ⟨he.qr.symm,hr⟩
      have hu : (I.erase q).erase r ⊂ I :=
        ssubset_iff_of_subset ((erase_subset _ _).trans (erase_subset _ _)) |>.mpr
          ⟨q,hq,by simp⟩
      have hp : ((I.erase q).erase r).card % 2 = 0 := by
        apply ih _ hu
        intro x hx
        obtain ⟨hxr,hx⟩ := mem_erase.mp hx
        obtain ⟨hxq,hx⟩ := mem_erase.mp hx
        obtain ⟨y,hy,hxy⟩ := h x hx
        refine ⟨y,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hy⟩⟩,hxy⟩
        · rintro rfl
          exact hxq (hxy.swap_last.unique he.swap_last)
        rintro rfl
        exact hxr (hxy.swap_last.unique he)
      have := card_erase_add_one hq
      have := card_erase_add_one hr'
      omega
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]

theorem pairedOff_even (S I : Finset Point) (p : Point) : (pairedOff S I p).card % 2 = 0 := by
  apply mates_even S p
  intro q hq
  obtain ⟨hq,r,hr,he⟩ := mem_filter.mp hq
  exact ⟨r,mem_filter.mpr ⟨hr,q,hq,he.swap_last⟩,he⟩

namespace System

theorem union_pairs (L : List (Finset Point)) (h : ∀ T ∈ L, StripPath S p T) :
    ∀ q ∈ union L, ∃ r ∈ union L, Regular S p q r := by
  induction L with
  | nil => simp [union]
  | cons T L ih =>
    intro q hq
    rw [union] at hq ⊢
    rcases mem_union.mp hq with ht|hl
    · obtain ⟨r,hr,he⟩ := (h T List.mem_cons_self).pairs q ht
      exact ⟨r,mem_union_left _ hr,he⟩
    obtain ⟨r,hr,he⟩ := ih (fun U hu => h U (List.mem_cons_of_mem T hu)) q hl
    exact ⟨r,mem_union_right _ hr,he⟩

variable (c : System S)

theorem charge_parity (h : c.Paths) (hp : p ∈ S) :
    (c.pivot p).charge % 2 = ((S.card:ℤ)-1)%2 := by
  have hpair := union_pairs (c.strips p) (h p hp)
  have he := mates_even S p (c.covered p) hpair
  have hs : c.covered p ⊆ S.erase p := by
    intro q hq
    obtain ⟨r,_,hr⟩ := hpair q hq
    exact mem_erase.mpr ⟨hr.pq.symm,hr.q_mem⟩
  have h₁ := card_sdiff_add_card_eq_card hs
  have h₂ := card_erase_add_one hp
  rw [Pivot.charge,holes_card,holes]
  omega

end System
end RealRows

def parityPrice (n a : ℤ) : ℤ := a+(n-1-a)%2

theorem parityPrice_le {n a b : ℤ} (h : a ≤ b) (hb : b%2 = (n-1)%2) :
    parityPrice n a ≤ b := by unfold parityPrice; omega

open RealRows

theorem RealRows.System.parity_price (c : System S) (hpath : c.Paths)
    (hf : F.full) (hl : F.noLine) :
    let a := ((smoothSet S F).card:ℤ)
    let k := ((S \ smoothSet S F).card:ℤ)
    parityPrice S.card ((8*a+8)/9)*k+a*parityPrice S.card (min (a-1) (k+8))-k*(k-1) ≤
      total c.pivots Pivot.charge := by
  intro a k
  let I := smoothSet S F
  have hu : I ⊆ S := smoothSet_subset S F
  have hi := sum_le_sum (s := I) fun p hp =>
    parityPrice_le (n := S.card) (c.interior_pay hpath hu hp
      (fun _ ht => c.smooth_inter hpath hf hl hp ht))
      (by have := c.charge_parity hpath (hu hp); have := pairedOff_even S I p; omega)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hi
  have ho := sum_le_sum (s := S \ I) fun p hp =>
    parityPrice_le (c.outside_smooth hpath hf hl hp)
      (c.charge_parity hpath (mem_sdiff.mp hp).1)
  rw [sum_const,nsmul_eq_mul,mul_comm] at ho
  rw [total_charge,← sum_sdiff hu (f := fun p => (c.pivot p).charge)]
  have ht := pairedOff_budget S I
  unfold a k I at *
  omega

theorem Violates.paired_parity (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 12 ≤ S.card) :
    let a := ((smoothSet S F).card:ℤ)
    let k := ((S \ smoothSet S F).card:ℤ)
    parityPrice S.card ((8*a+8)/9)*k+a*parityPrice S.card (min (a-1) (k+8))-k*(k-1) ≤
      90*(defects S:ℤ)-288 := by
  obtain ⟨c,_,hc⟩ := hv.rim_charge hn
  have := c.system.parity_price c.paths hf hl
  dsimp only at *
  omega

end Orchard

#print axioms Orchard.RealRows.mates_even
#print axioms Orchard.RealRows.System.charge_parity
#print axioms Orchard.Violates.paired_parity
