import Orchard.DualWheel

/-!
# Counting the sectors of a double crossing

Keep all signs away from p and q fixed at one of the two vertex
rays. At most eight sign sets occur. Flipping either support
permutes these sets. On the resulting squares an opposite pair
of extendible base edges requires a nontriangular sector.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point} {p q : Point}

def sectors (S : Finset Point) (p q : Point) :=
  S.powerset.filter fun A => Weak S A (cross p q) ∨ Weak S A (opposite (cross p q))

def wings (S : Finset Point) (p q : Point) :=
  (corners S p q).filter fun A => Wing S A p q

theorem corners_sectors (hpq : p ≠ q) : corners S p q ⊆ sectors S p q := by
  intro A hA
  obtain ⟨ha,ht,hp,hq⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨mem_powerset.mpr (mem_chambers.mp ha).1,ht.vertex hp hq hpq⟩

theorem sectors_le (ho : pointsOn S (line p q) = {p,q}) :
    (sectors S p q).card ≤ 8 := by
  have hi : Set.InjOn (cornerCode S p q) (↑(sectors S p q) : Set (Finset Point)) := by
    intro A ha B hb he
    obtain ⟨ha,hwa⟩ := mem_filter.mp ha
    obtain ⟨hb,hwb⟩ := mem_filter.mp hb
    have he' : (p ∈ A ↔ p ∈ B) ∧ (q ∈ A ↔ q ∈ B) ∧
        (Weak S A (cross p q) ↔ Weak S B (cross p q)) := by
      simpa only [cornerCode,Prod.mk.injEq,decide_eq_decide] using he
    obtain ⟨hep,heq,hew⟩ := he'
    ext r
    by_cases hr : r ∈ S
    · by_cases hl : r ∈ line p q
      · have hm : r ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hr,hl⟩
        rw [ho,mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl
        exacts [hep,heq]
      have hz : val r (cross p q) ≠ 0 := mt cross_zero.mp hl
      by_cases hw : Weak S A (cross p q)
      · exact (hw.sign hr hz).trans ((hew.mp hw).sign hr hz).symm
      have hn : val r (opposite (cross p q)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
      exact ((hwa.resolve_left hw).sign hr hn).trans
        ((hwb.resolve_left (mt hew.mpr hw)).sign hr hn).symm
    exact iff_of_false (fun h => hr (mem_powerset.mp ha h)) (fun h => hr (mem_powerset.mp hb h))
  have hu : (sectors S p q).card ≤ (univ : Finset (Bool × Bool × Bool)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rwa [show (univ : Finset (Bool × Bool × Bool)).card = 8 by decide] at hu

theorem sector_flip {r : Point} (ha : A ∈ sectors S p q) (hr : r ∈ S)
    (hl : r ∈ line p q) : flip A r ∈ sectors S p q := by
  obtain ⟨h,hw⟩ := mem_filter.mp ha
  have hh := mem_powerset.mp h
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hw.imp (fun he => he.flip (cross_zero.mpr hl))
    (fun he => he.flip (by rw [val_opposite,cross_zero.mpr hl,neg_zero]))⟩
  intro t ht
  by_cases he : t = r
  · exact he.symm ▸ hr
  exact hh ((mem_flip he).mp ht)

theorem sector_sum {r : Point} (hr : r ∈ S) (hl : r ∈ line p q) (g : Finset Point → ℕ) :
    ∑ A ∈ sectors S p q, g (flip A r) = ∑ A ∈ sectors S p q, g A := by
  apply sum_bij' (fun A _ => flip A r) (fun A _ => flip A r)
  · exact fun _ ha => sector_flip ha hr hl
  · exact fun _ ha => sector_flip ha hr hl
  · exact fun A _ => flip_flip A r
  · exact fun A _ => flip_flip A r
  · exact fun _ _ => rfl

theorem corner_wing_le (hs : Spans S) (hn : maxLine S + 4 < S.card) (hpq : p ≠ q)
    (ho : pointsOn S (line p q) = {p,q}) :
    (corners S p q).card + (wings S p q).card ≤ 12 := by
  have hp : p ∈ S := (mem_pointsOn.mp (show p ∈ pointsOn S (line p q) by simp [ho])).1
  have hq : q ∈ S := (mem_pointsOn.mp (show q ∈ pointsOn S (line p q) by simp [ho])).1
  let T := sectors S p q
  let w := fun A => if A ∈ wings S p q then 1 else 0
  let c := fun A => if A ∈ corners S p q then 1 else 0
  have hh (A : Finset Point) :
      w A + w (oppositeSector A p q) + c (flip A p) + c (flip A q) ≤ 3 := by
    unfold w c
    split_ifs with ha hd hb hc
    · exact (opposite_wings hs hn (mem_filter.mp ha).2 (mem_filter.mp hd).2 hb hc).elim
    all_goals decide
  have ht := sum_le_sum (s := T) (fun A _ => hh A)
  have hw : ∑ A ∈ T, w A = (wings S p q).card := by
    unfold w
    rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr]
    exact (filter_subset _ _).trans (corners_sectors hpq)
  have hc : ∑ A ∈ T, c A = (corners S p q).card := by
    unfold c
    rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr]
    exact corners_sectors hpq
  have hw' : ∑ A ∈ T, w (oppositeSector A p q) = (wings S p q).card :=
    (sector_sum hp (left_mem_line p q) (fun A => w (flip A q))).trans
      ((sector_sum hq (right_mem_line p q) w).trans hw)
  simp only [sum_add_distrib,hw',hw,sum_const,smul_eq_mul] at ht
  have hx : ∑ A ∈ T, c (flip A p) = (corners S p q).card :=
    (sector_sum hp (left_mem_line p q) c).trans hc
  have hy : ∑ A ∈ T, c (flip A q) = (corners S p q).card :=
    (sector_sum hq (right_mem_line p q) c).trans hc
  have : T.card ≤ 8 := sectors_le ho
  omega

theorem wings_le (hs : Spans S) (hn : maxLine S + 4 < S.card) (hpq : p ≠ q)
    (ho : pointsOn S (line p q) = {p,q}) : (wings S p q).card ≤ 6 := by
  have := corner_wing_le hs hn hpq ho
  have : (wings S p q).card ≤ (corners S p q).card := card_le_card (filter_subset _ _)
  omega

end Orchard.Dual

#print axioms Orchard.Dual.corner_wing_le
#print axioms Orchard.Dual.wings_le
