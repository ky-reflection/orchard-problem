import Orchard.WiringAxes
import Orchard.IsolatedSigns

/-!
# An arbitrary pair of isolated axis points

The third point r on the axis is allowed to have positive ordinary
degree. The finite chart has coordinates X and Y doubled, and a
diagonal direction X+Y. Its singleton fibres count the ordinary
lines through r.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM Small

structure ArcGrid (S : Finset Point) (p q r c : Point) (u : ℝ) (m : ℕ) : Prop
    extends PairedGrid S p q c m where
  small : highLines S = ∅
  left : p ∈ isolated S
  right : q ∈ isolated S
  blocker : r ∈ pointsOn S (line p q)
  rp : r ≠ p
  rq : r ≠ q
  nonzero : u ≠ 0
  nonunit : 1-u ≠ 0
  first_eq : r.1 - p.1 = u * (q.1 - p.1)
  second_eq : r.2 - p.2 = u * (q.2 - p.2)

def axisX (p q c : Point) (u : ℝ) (x : Point) : ℝ := (1-u)*coord p q c x
def axisY (p q c : Point) (u : ℝ) (x : Point) : ℝ := (-u)*coord q p c x

variable {S : Finset Point} {p q r c a b : Point} {l : Set Point} {u : ℝ} {m : ℕ}

theorem arc_grid (hn : S.card = 2*m+3) (hm : 0 < m) (hh : highLines S = ∅)
    (hp : p ∈ isolated S) (hq : q ∈ isolated S) (hne : p ≠ q) :
    ∃ r c u, ArcGrid S p q r c u m := by
  have hs := (mem_filter.mp hp).1
  have ht := (mem_filter.mp hq).1
  have he := (mem_tripleLines.mp (isolated_line hp ht hne)).2
  have hs' := off_card S p q
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (off S p q).card by omega)
  have hc' := (mem_off.mp hc).2
  have hg := paired_grid (m := m) hs ht hc (by omega)
    (doubled_of_isolated hp hc') (doubled_of_isolated hq (outside_swap hc'))
  have hsub : ¬ pointsOn S (line p q) ⊆ {p,q} := by
    intro h
    have := card_le_card h
    rw [he,card_pair hne] at this
    omega
  obtain ⟨r,hr,hne'⟩ := not_subset.mp hsub
  rw [mem_insert,mem_singleton,not_or] at hne'
  obtain ⟨u,hu,hv,hx,hy⟩ := ratio_of_third hne (mem_pointsOn.mp hr).2 hne'.1 hne'.2
  exact ⟨r,c,u,hg,hh,hp,hq,hr,hne'.1,hne'.2,hu,hv,hx,hy⟩

theorem isolated_off_ordinary (hp : p ∈ isolated S) (hl : l ∈ ordinaryLines S) : p ∉ l := by
  intro h
  obtain ⟨q,hq,hne,rfl⟩ := matched_end hl (mem_pointsOn.mpr ⟨(mem_filter.mp hp).1,h⟩)
  have := (mem_ordinaryLines.mp hl).2
  have := (mem_tripleLines.mp (isolated_line hp hq hne)).2
  omega

namespace ArcGrid
variable (g : ArcGrid S p q r c u m)
include g

theorem ne : p ≠ q := fun he => (mem_off.mp g.third).2 (by simp [he,Collinear])

theorem on_axis : pointsOn S (line p q) = {p,q,r} :=
  isolated_axis_points g.left g.second (mem_pointsOn.mp g.blocker).1 g.ne g.rp g.rq
    (mem_pointsOn.mp g.blocker).2

omit g in
theorem diagonal_eq : axisX p q c u + axisY p q c u = diagonal p q c u := by
  funext a
  simp only [Pi.add_apply,axisX,axisY,diagonal]
  ring

theorem chart : ExactChart (off S p q) (off S p q) (axisX p q c u) (axisY p q c u) :=
  (finite_chart g.toPairedGrid g.small).scale g.nonunit (neg_ne_zero.mpr g.nonzero)

theorem horizontal : Twice (off S p q) (axisX p q c u) := Twice.scale g.rows g.nonunit

theorem vertical : Twice (off S p q) (axisY p q c u) :=
  Twice.scale g.columns (neg_ne_zero.mpr g.nonzero)

theorem fibres (ha : a ∈ off S p q) :
    ((off S p q).filter fun b =>
      (axisX p q c u + axisY p q c u) b = (axisX p q c u + axisY p q c u) a).card ≤ 2 := by
  rw [diagonal_eq]
  exact diagonal_cap g.blocker g.rq (mem_off.mp g.third).2 g.first_eq g.second_eq g.small _ ha

theorem paired_count :
    2 * (pairs (off S p q) (axisX p q c u + axisY p q c u)).card +
      (incidentLines S r 2).card = 2*m := by
  rw [diagonal_eq]
  have hl := isolated_line g.left g.second g.ne
  have hd := diagonal_count g.blocker g.rq (mem_off.mp g.third).2 g.first_eq g.second_eq hl
  have := incident_partition_no_high (mem_pointsOn.mp g.blocker).1 g.small
  have := off_card S p q
  have := (mem_tripleLines.mp hl).2
  have := g.size
  omega

theorem finite_of_avoids (hp : p ∉ l) (hq : q ∉ l) (hr : r ∉ l) :
    pointsOn S l ⊆ off S p q := by
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_pointsOn.mp ha
  refine mem_off.mpr ⟨ha,?_⟩
  intro h
  have he : a ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨ha,h⟩
  rw [g.on_axis,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> contradiction

theorem points_of_avoids (hp : p ∉ l) (hq : q ∉ l) (hr : r ∉ l) :
    pointsOn S l = pointsOn (off S p q) l := by
  ext a
  exact ⟨fun ha => mem_pointsOn.mpr ⟨g.finite_of_avoids hp hq hr ha,(mem_pointsOn.mp ha).2⟩,
    fun ha => mem_pointsOn.mpr ⟨(mem_off.mp (mem_pointsOn.mp ha).1).1,(mem_pointsOn.mp ha).2⟩⟩

theorem avoids_iff (ha : a ∈ off S p q) (hb : b ∈ off S p q) :
    (p ∉ line a b ∧ q ∉ line a b ∧ r ∉ line a b) ↔
      (axisX p q c u a ≠ axisX p q c u b ∧ axisY p q c u a ≠ axisY p q c u b ∧
      (axisX p q c u + axisY p q c u) a ≠ (axisX p q c u + axisY p q c u) b) := by
  have h₀ := (mem_off.mp g.third).2
  have h₁ := (mem_off.mp ha).2
  have h₂ := (mem_off.mp hb).2
  rw [diagonal_eq,← area_ne_iff,← area_ne_iff,← area_ne_iff]
  simp only [ne_eq,area_eq_zero,← coord_eq_iff h₀ h₁ h₂,
    ← coord_eq_iff (outside_swap h₀) (outside_swap h₁) (outside_swap h₂),
    ← diagonal_eq_iff h₀ h₁ h₂ g.first_eq g.second_eq,axisX,axisY,
    mul_right_inj' g.nonunit,mul_right_inj' (neg_ne_zero.mpr g.nonzero)]
  exact and_congr ne_comm (and_congr ne_comm ne_comm)

end ArcGrid
end Orchard.Wiring

#print axioms Orchard.Wiring.arc_grid
#print axioms Orchard.Wiring.ArcGrid.paired_count
#print axioms Orchard.Wiring.ArcGrid.avoids_iff
