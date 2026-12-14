import Orchard.DualFace
import Mathlib.Data.Fintype.Prod

/-!
# Incidences at exceptional vertices

Two named sides, their signs and one of the two antipodal directions
determine a triangle. At a multiple point the remaining signs there
are already forced on the open wall of the first named side.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S A B : Finset Point} {p q r : Point} {x y : V}

theorem Weak.sign (h : Weak S A x) (hp : p ∈ S) (hne : val p x ≠ 0) :
    p ∈ A ↔ 0 < val p x := by
  have hh := lt_of_le_of_ne (h p hp) (Ne.symm (signed_ne.mpr hne))
  by_cases ha : p ∈ A
  · simp only [signed,ite_eq_left ha] at hh
    exact iff_of_true ha hh
  · simp only [signed,ite_eq_right ha,neg_pos] at hh
    exact iff_of_false ha hh.not_gt

theorem same_direction (hx : val p x = 0) (hy : val p y = 0) (ht : p ≠ q)
    (hr : r ∈ line p q) (hq : val q x ≠ 0) (he : 0 < val q x ↔ 0 < val q y)
    (hq' : val q y ≠ 0) : 0 < val r x ↔ 0 < val r y := by
  let z := mix x y (val q y) (-val q x)
  have hpz : val p z = 0 := by simp only [z,val_mix,hx,hy,mul_zero,zero_add]
  have hqz : val q z = 0 := by unfold z; rw [val_mix]; ring1
  have hz := zero_third hpz hqz ht hr
  rw [show z = mix x y (val q y) (-val q x) from rfl,val_mix,neg_mul,
    ← sub_eq_add_neg,sub_eq_zero] at hz
  rcases lt_or_gt_of_ne hq with h | h
  · have h' := lt_of_le_of_ne (not_lt.mp (mt he.mpr h.not_gt)) hq'
    have he' := congrArg Neg.neg hz
    rw [← neg_mul,← neg_mul] at he'
    rw [← mul_pos_iff_of_pos_left (neg_pos.mpr h'),he',mul_pos_iff_of_pos_left (neg_pos.mpr h)]
  · rw [← mul_pos_iff_of_pos_left (he.mp h),hz,mul_pos_iff_of_pos_left h]

theorem wall_sign (ha : A ∈ chambers S) (hb : B ∈ chambers S)
    (hp : p ∈ sides S A) (hp' : p ∈ sides S B) (hq : q ∈ S) (hne : p ≠ q)
    (he : q ∈ A ↔ q ∈ B) (hr : r ∈ S) (hrp : r ≠ p) (hl : r ∈ line p q) :
    r ∈ A ↔ r ∈ B := by
  have hm := sides_subset _ _ hp
  obtain ⟨x,hx,hs⟩ := (mem_sides (mem_chambers.mp ha).1 hm).mp hp
  obtain ⟨y,hy,ht⟩ := (mem_sides (mem_chambers.mp hb).1 hm).mp hp'
  have h₁ := mem_erase.mpr ⟨hne.symm,hq⟩
  have h₂ := mem_erase.mpr ⟨hrp,hr⟩
  rw [hs.sign h₁,ht.sign h₁] at he
  rw [hs.sign h₂,ht.sign h₂]
  exact same_direction hx hy hne hl (hs.ne h₁) he (ht.ne h₁)

def corners (S : Finset Point) (p q : Point) :=
  (chambers S).filter fun A => Tri S A ∧ p ∈ sides S A ∧ q ∈ sides S A

def cornerCode (S : Finset Point) (p q : Point) (A : Finset Point) : Bool × Bool × Bool :=
  (decide (p ∈ A),decide (q ∈ A),decide (Weak S A (cross p q)))

theorem code_injective (hne : p ≠ q) :
    Set.InjOn (cornerCode S p q) (↑(corners S p q) : Set (Finset Point)) := by
  intro A ha B hb he
  obtain ⟨_,hta,hpa,hqa⟩ := mem_filter.mp ha
  obtain ⟨_,htb,hpb,hqb⟩ := mem_filter.mp hb
  have he' : (p ∈ A ↔ p ∈ B) ∧ (q ∈ A ↔ q ∈ B) ∧
      (Weak S A (cross p q) ↔ Weak S B (cross p q)) := by
    simpa only [cornerCode,Prod.mk.injEq,decide_eq_decide] using he
  obtain ⟨hep,heq,hew⟩ := he'
  ext r
  by_cases hr : r ∈ S
  · by_cases he : r = p
    · subst r; exact hep
    by_cases hl : r ∈ line p q
    · exact wall_sign hta.1 htb.1 hpa hpb (sides_subset _ _ hqa) hne heq hr he hl
    have hne' : val r (cross p q) ≠ 0 := mt cross_zero.mp hl
    by_cases hw : Weak S A (cross p q)
    · exact (hw.sign hr hne').trans ((hew.mp hw).sign hr hne').symm
    have hw' : val r (opposite (cross p q)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
    have h₁ := (hta.vertex hpa hqa hne).resolve_left hw
    have h₂ := (htb.vertex hpb hqb hne).resolve_left (mt hew.mpr hw)
    exact (h₁.sign hr hw').trans (h₂.sign hr hw').symm
  exact iff_of_false (fun h => hr ((mem_chambers.mp hta.1).1 h))
    (fun h => hr ((mem_chambers.mp htb.1).1 h))

theorem corners_le (S : Finset Point) (hne : p ≠ q) : (corners S p q).card ≤ 8 := by
  have hu : (corners S p q).card ≤ (univ : Finset (Bool × Bool × Bool)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) (code_injective hne)
  rwa [show (univ : Finset (Bool × Bool × Bool)).card = 8 by decide] at hu

end Orchard.Dual

#print axioms Orchard.Dual.wall_sign
#print axioms Orchard.Dual.code_injective
#print axioms Orchard.Dual.corners_le
