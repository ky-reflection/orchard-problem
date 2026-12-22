import Orchard.AxisSectors

/-!
# Counting all reversals of the three open sectors

Each ordered pair of distinct wires either ties on exactly one axis
or contributes to exactly one open sector. This gives the event
count without any assumption about the order of disjoint reversals.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

variable {S T : Finset Point} {X Y Z : Point → ℝ} {a b p q r c : Point} {u : ℝ} {m : ℕ}

def sectorTriples (T : Finset Point) (X Y : Point → ℝ) :=
  (crossings T T (-X) Y 3).card + (crossings T T X (X+Y) 3).card +
    (crossings T T (X+Y) Y 3).card

theorem Chart.inv_sum (h : Chart S T X Y) :
    ∑ a ∈ T, (inversions T X Y a).card =
      2*(crossings S T X Y 2).card + 6*(crossings S T X Y 3).card := by
  have he : ∑ a ∈ T, (inversions T X Y a).card =
      ∑ a ∈ T, ((events S T X Y a 2).card + 2*(events S T X Y a 3).card) :=
    sum_congr rfl fun _ ha => h.inv_count ha
  rw [he,sum_add_distrib,← mul_sum,h.sum_events (by decide : 2 ≤ 2),
    h.sum_events (by decide : 2 ≤ 3)]
  omega

theorem fibre_squares (hc : ∀ a ∈ T, (T.filter fun b => Z b = Z a).card ≤ 2) :
    (∑ a ∈ T, (T.filter fun b => Z b = Z a).card) =
      T.card + 2*(pairs T Z).card := by
  have hmap : ∀ a ∈ T, Z a ∈ T.image Z := fun _ ha => mem_image_of_mem _ ha
  rw [← sum_fiberwise_of_maps_to hmap,card_eq_sum_card_image Z T]
  simp only [pairs,card_eq_sum_ones ((T.image Z).filter _),sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have hu : ∀ x ∈ T.filter (fun b => Z b = Z a),
      (T.filter fun b => Z b = Z x).card = (T.filter fun b => Z b = Z a).card := by
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [← sum_filter,sum_const_nat hu]
  have := hc a ha
  have := card_pos.mpr (show (T.filter fun b => Z b = Z a).Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  have he : (T.filter fun b => Z b = Z a).card = 1 ∨
      (T.filter fun b => Z b = Z a).card = 2 := by omega
  rcases he with h|h <;> simp [h]

theorem inversion_partition (hi : Separates T X Y) (hx : Twice T X) (hy : Twice T Y)
    (ha : a ∈ T) :
    (inversions T (-X) Y a).card + (inversions T X (X+Y) a).card +
      (inversions T (X+Y) Y a).card + 2 + (T.filter fun b => (X+Y) b = (X+Y) a).card =
      T.card := by
  have h₀ : (T.filter fun b => b = a).card = 1 := by
    have hh : (T.filter fun b => b = a) = {a} := by
      ext b
      rw [mem_filter,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ ha,h⟩⟩
    rw [hh,card_singleton]
  have he : (inversions T (-X) Y a).card + (inversions T X (X+Y) a).card +
      (inversions T (X+Y) Y a).card + (T.filter fun b => X b = X a).card +
      (T.filter fun b => Y b = Y a).card + (T.filter fun b => (X+Y) b = (X+Y) a).card =
      T.card + 2*(T.filter fun b => b = a).card := by
    simp only [inversions,card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have hf := (split_sign X Y a b).2.2
    by_cases h : b = a
    · simp [h,Inv]
    have hne : X a = X b → Y a = Y b → False := fun h₁ h₂ => h (hi _ ha _ hb h₁ h₂).symm
    by_cases h' : X a ≠ X b ∧ Y a ≠ Y b ∧ (X+Y) a ≠ (X+Y) b
    · obtain ⟨hne₁,hne₂,hne₃⟩ := h'
      simp only [h,hne₁.symm,hne₂.symm,hne₃.symm,ite_false]
      obtain ⟨hd,hd',_⟩ := split_sign X Y a b
      rcases sector_cases X Y a b hne₁ hne₂ hne₃ with h|h|h <;> grind
    have hf' := mt hf h'
    rw [not_or,not_or] at hf'
    simp only [hf'.1,hf'.2.1,hf'.2.2,h,ite_false,Pi.add_apply] at *
    grind
  rw [hx _ ha,hy _ ha,h₀] at he
  omega

theorem sector_equation (h : ExactChart T T X Y) (hx : Twice T X) (hy : Twice T Y)
    (hz : ∀ a ∈ T, (T.filter fun b => (X+Y) b = (X+Y) a).card ≤ 2) :
    2*((outerSector T X Y).card + innerCount T X Y) + 6*sectorTriples T X Y +
      3*T.card + 2*(pairs T (X+Y)).card = T.card*T.card := by
  have he := sum_const_nat (fun _ ha => inversion_partition h.distinct hx hy ha)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    h.opposite.inv_sum,h.add_right.inv_sum,h.add_left.inv_sum,
    fibre_squares hz,sum_const,nsmul_eq_mul] at he
  simp only [Nat.cast_id] at he
  unfold outerSector innerCount toDiagonal fromDiagonal sectorTriples
  omega

theorem ArcGrid.triple_count (g : ArcGrid S p q r c u m) :
    let T := off S p q
    let X := axisX p q c u
    let Y := axisY p q c u
    2*(ordinaryLines S).card + 6*sectorTriples T X Y + 8*m =
      4*m*m + 3*(incidentLines S r 2).card := by
  have he := sector_equation g.chart g.horizontal g.vertical (fun _ => g.fibres)
  have := g.paired_count
  have := g.ordinary_count
  rw [g.size,show 2*m*(2*m) = 4*m*m by ring] at he
  dsimp only
  omega

end Orchard.Wiring

#print axioms Orchard.Wiring.sector_equation
#print axioms Orchard.Wiring.ArcGrid.triple_count
