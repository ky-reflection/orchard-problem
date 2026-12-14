import Orchard.WiringThird
import Orchard.SmallDiagonal
import Orchard.EditFamily

/-!
# Three collinear isolated originals cost ordinary lines

Send all three to infinity. Each resulting parallel class is doubled,
and rescaling the first two coordinates makes the third their sum.
The sector bound applies to the finite set while counting only lines
which keep their original multiplicity.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S T : Finset Point} {X Y : Point → ℝ} {p q r c : Point}
  {m : ℕ} {s t : ℝ}

theorem Twice.scale (h : Twice T X) (hs : s ≠ 0) :
    Twice T (fun a => s * X a) := by
  intro a ha
  simp only [mul_right_inj' hs]
  exact h a ha

theorem ExactChart.scale (h : ExactChart T T X Y) (hs : s ≠ 0) (ht : t ≠ 0) :
    ExactChart T T (fun a => s*X a) (fun a => t*Y a) := by
  refine ⟨⟨h.subset,h.small,?_,?_,?_⟩,?_⟩
  · intro a ha b hb hx hy
    exact h.distinct _ ha _ hb (mul_left_cancel₀ hs hx) (mul_left_cancel₀ ht hy)
  · intro a ha b hb c hc he
    linear_combination s*t*(h.collinear _ ha _ hb _ hc he)
  · exact fun _ _ _ _ _ _ _ he => (mem_pointsOn.mp he).1
  intro a ha b hb c hc he
  apply h.reflects _ ha _ hb _ hc
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination he

theorem finite_chart (g : PairedGrid S p q c m) (hh : highLines S = ∅) :
    ExactChart (off S p q) (off S p q) (coord p q c) (coord q p c) := by
  refine ⟨⟨Subset.refl _,highLines_empty_of_subset (filter_subset _ _) hh,?_,?_,?_⟩,?_⟩
  · exact fun _ ha _ hb hx hy => g.distinct ha hb (Prod.ext hx hy)
  · exact fun _ ha _ hb _ hc he => (g.collinear _ ha _ hb _ hc).mpr (mem_line.mp he)
  · exact fun _ _ _ _ _ _ _ he => (mem_pointsOn.mp he).1
  exact fun _ ha _ hb _ hc he => mem_line.mpr ((g.collinear _ ha _ hb _ hc).mp he)

theorem isolated_directions (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hp : p ∈ isolated S) (hq : q ∈ isolated S) (hr : r ∈ isolated S)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hl : r ∈ line p q) :
    ∃ T : Finset Point, ∃ X Y : Point → ℝ, ExactChart T T X Y ∧
      T.card = 2*m ∧ Twice T X ∧ Twice T Y ∧ Twice T (X+Y) ∧ T ⊆ S ∧
      ∀ a ∈ T, ∀ b ∈ T, X a ≠ X b → Y a ≠ Y b → (X+Y) a ≠ (X+Y) b →
        pointsOn S (line a b) ⊆ T := by
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have hr' := (mem_filter.mp hr).1
  have hcard := (mem_tripleLines.mp (isolated_line hp hq' hpq)).2
  have he : pointsOn S (line p q) = {p,q,r} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset (mem_pointsOn.mpr ⟨hp',left_mem_line _ _⟩)
        (insert_subset (mem_pointsOn.mpr ⟨hq',right_mem_line _ _⟩)
          (singleton_subset_iff.mpr (mem_pointsOn.mpr ⟨hr',hl⟩)))
    rw [hcard]
    simp [hpq,hrp.symm,hrq.symm]
  have hs := off_card S p q
  have ht : (off S p q).card = 2*m := by omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (off S p q).card by omega)
  have hc' := (mem_off.mp hc).2
  have g := paired_grid hp' hq' hc ht (doubled_of_isolated hp hc')
    (doubled_of_isolated hq (outside_swap hc'))
  obtain ⟨u,hu,hv,h₁,h₂⟩ := ratio_of_third hpq hl hrp hrq
  let X (a : Point) := (1-u)*coord p q c a
  let Y (a : Point) := (-u)*coord q p c a
  have hd : X+Y = diagonal p q c u := by
    funext a
    simp only [Pi.add_apply,X,Y,diagonal]
    ring
  have hx : Twice (off S p q) X := Twice.scale g.rows hv
  have hy : Twice (off S p q) Y := Twice.scale g.columns (neg_ne_zero.mpr hu)
  have hz : Twice (off S p q) (X+Y) := by
    rw [hd]
    intro a ha
    rw [diagonal_fibre hl hrq hc' ha h₁ h₂,
      card_erase_of_mem (mem_pointsOn.mpr ⟨hr',left_mem_line _ _⟩)]
    have hne : r ≠ a := fun e => (mem_off.mp ha).2 (e ▸ hl)
    rw [(mem_tripleLines.mp (isolated_line hr (mem_off.mp ha).1 hne)).2]
  refine ⟨off S p q,X,Y,(finite_chart g hh).scale hv (neg_ne_zero.mpr hu),
    ht,hx,hy,hz,filter_subset _ _,?_⟩
  intro a ha b hb hx' hy' hz' z hz
  obtain ⟨hs,hz⟩ := mem_pointsOn.mp hz
  obtain ⟨ha,hp''⟩ := mem_off.mp ha
  obtain ⟨hb,hq''⟩ := mem_off.mp hb
  refine mem_off.mpr ⟨hs,?_⟩
  intro hm
  have hm' : z ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hs,hm⟩
  rw [he,mem_insert,mem_insert,mem_singleton] at hm'
  rw [← area_eq_zero,area_cycle a b z,area_cycle b z a,area_eq_zero] at hz
  rcases hm' with ez|ez|ez <;> subst z
  · exact hx' (congrArg (fun v => (1-u)*v) ((coord_eq_iff hc' hp'' hq'').mpr hz).symm)
  · exact hy' (congrArg (fun v => (-u)*v) ((coord_eq_iff (outside_swap hc')
      (outside_swap hp'') (outside_swap hq'')).mpr hz).symm)
  apply hz'
  change (X+Y) a = (X+Y) b
  rw [hd]
  exact ((diagonal_eq_iff hc' hp'' hq'' h₁ h₂).mpr hz).symm

theorem isolated_third (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hp : p ∈ isolated S) (hq : q ∈ isolated S) (hr : r ∈ isolated S)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hl : r ∈ line p q) :
    3*((m+1)/2) ≤ (ordinaryLines S).card := by
  obtain ⟨T,X,Y,h,ht,hx,hy,hz,hs,hw⟩ :=
    isolated_directions hn hm hh hp hq hr hpq hrp hrq hl
  exact three_sectors h ht hm hx hy hz hs hw

end Orchard.Wiring

#print axioms Orchard.Wiring.isolated_third
