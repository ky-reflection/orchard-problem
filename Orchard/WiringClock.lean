import Orchard.WiringGrid

/-!
# A slope clock for a wiring sector

Points move by (X,Y) ↦ (X,Y−tX) for t < 0. An inversion occurs at
its unique negative slope. Event lines with equal time may be ordered
arbitrarily because a level set of Y−tX is exactly one such line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring
open KM

structure ExactChart (S T : Finset Point) (X Y : Point → ℝ) : Prop extends Chart S T X Y where
  reflects : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    (X b - X a)*(Y c - Y a) = (Y b - Y a)*(X c - X a) → c ∈ line a b

def blocks (S T : Finset Point) (X Y : Point → ℝ) :=
  crossings S T X Y 2 ∪ crossings S T X Y 3

/-- The set of lines already reversed determines every comparison. -/
def state (H : Finset (Set Point)) (X Y : Point → ℝ) (a b : Point) : Prop :=
  if line a b ∈ H then Before X Y b a else Before X Y a b

variable {S T : Finset Point} {X Y : Point → ℝ} {a b c p q : Point}
  {l : Set Point} {H : Finset (Set Point)} {t : ℝ} {m : ℕ}

theorem LeafGrid.exactChart (g : LeafGrid S p q c m) :
    ExactChart S (off S p q) (coord p q c) (coord q p c) :=
  ⟨g.chart,fun _ ha _ hb _ hc he => mem_line.mpr ((g.collinear _ ha _ hb _ hc).mp he)⟩

theorem gradient_iff (hx : X a ≠ X b) :
    gradient X Y a b = t ↔ tilt X Y t a = tilt X Y t b := by
  rw [gradient,div_eq_iff (sub_ne_zero.mpr hx.symm)]
  unfold tilt
  constructor <;> intro h <;> linear_combination -h

theorem inv_iff : Inv X Y a b ↔ X a ≠ X b ∧ gradient X Y a b < 0 := by
  have he : tilt X Y 0 = Y := by funext x; simp [tilt]
  simpa only [he] using tilt_lower X Y a b 0

theorem before_tilt (X Y : Point → ℝ) (a b : Point) (t : ℝ) :
    Before X (tilt X Y t) a b ↔ Before X Y a b := by
  by_cases e : X a = X b
  · simp [Before,tilt,e]
  simp [Before,e]

theorem block_cases (hl : l ∈ blocks S T X Y) :
    (pointsOn S l).card = 2 ∨ (pointsOn S l).card = 3 := by
  rcases mem_union.mp hl with h | h
  · exact .inl (mem_ordinaryLines.mp (mem_filter.mp h).1).2
  exact .inr (mem_tripleLines.mp (mem_filter.mp h).1).2

theorem block_line (hl : l ∈ blocks S T X Y) : IsLine l := by
  rcases mem_union.mp hl with h | h
  · exact (mem_ordinaryLines.mp (mem_filter.mp h).1).1
  exact (mem_tripleLines.mp (mem_filter.mp h).1).1

theorem block_pair (hl : l ∈ blocks S T X Y) :
    ∃ a ∈ T, ∃ b ∈ T, Inv X Y a b ∧ line a b = l := by
  rcases mem_union.mp hl with h | h <;> exact (mem_filter.mp h).2

theorem switch (A B C D : Prop) [Decidable C]
    (h : C ↔ (A ∧ ¬ B) ∨ (B ∧ ¬ A)) (he : D ↔ ¬ A) :
    (if C then D else A) ↔ B := by
  by_cases a : A <;> by_cases b : B <;> simp_all

namespace Chart
variable (h : Chart S T X Y)
include h

theorem block_finite (hl : l ∈ blocks S T X Y) : pointsOn S l ⊆ T := by
  rcases mem_union.mp hl with hl | hl <;> exact h.covered hl

theorem block_inv (hl : l ∈ blocks S T X Y) (ha : a ∈ pointsOn S l)
    (hb : b ∈ pointsOn S l) (hne : a ≠ b) : Inv X Y a b := by
  obtain ⟨x,hx,y,hy,he,rfl⟩ := block_pair hl
  exact h.all_inv hx hy he ha hb hne

theorem inv_block (ha : a ∈ T) (hb : b ∈ T) (he : Inv X Y a b) : line a b ∈ blocks S T X Y := by
  have hl : line a b ∈ lines S :=
    mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨h.subset ha,h.subset hb,he.ne⟩,rfl⟩
  have hc := (mem_lines.mp hl).2
  have h₄ : (pointsOn S (line a b)).card < 4 := by
    by_contra! hgt
    have hh : line a b ∈ highLines S := mem_filter.mpr ⟨hl,hgt⟩
    simp [h.small] at hh
  have hm {m : ℕ} (e : (pointsOn S (line a b)).card = m) :
      line a b ∈ crossings S T X Y m :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hl,e⟩,a,ha,b,hb,he,rfl⟩
  exact mem_union.mpr ((show (pointsOn S (line a b)).card = 2 ∨
    (pointsOn S (line a b)).card = 3 by omega).imp (fun e => hm e) (fun e => hm e))

theorem before_neg (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
    Before X Y b a ↔ ¬ Before X Y a b := by
  have hd : X a = X b → Y a ≠ Y b := fun e f => hne (h.distinct _ ha _ hb e f)
  unfold Before
  grind

theorem end_state (ha : a ∈ T) (hb : b ∈ T) :
    state (blocks S T X Y) X Y a b ↔ Before Y X a b := by
  by_cases hne : a = b
  · subst b
    simp [state,Before]
  have he : line a b ∈ blocks S T X Y ↔ Inv X Y b a := by
    exact ⟨fun hm => h.block_inv hm (mem_pointsOn.mpr ⟨h.subset hb,right_mem_line _ _⟩)
      (mem_pointsOn.mpr ⟨h.subset ha,left_mem_line _ _⟩) (Ne.symm hne),
      fun he => h.inv_block ha hb he.symm⟩
  exact switch _ _ _ _ (he.trans (before_xor X Y b a)) (h.before_neg ha hb hne)

end Chart

/-- A choice of event time accompanied by the exact level set on the finite chart. -/
structure Clock (S T : Finset Point) (X Y : Point → ℝ) (time : Set Point → ℝ) : Prop
    extends ExactChart S T X Y where
  time_neg : ∀ l ∈ blocks S T X Y, time l < 0
  level : ∀ l ∈ blocks S T X Y, ∀ a ∈ pointsOn S l, ∀ b ∈ T,
    tilt X Y (time l) b = tilt X Y (time l) a ↔ b ∈ l

namespace ExactChart
variable (h : ExactChart S T X Y)
include h

theorem opposite : ExactChart S T (-X) Y := by
  refine ⟨h.toChart.flip,?_⟩
  intro a ha b hb c hc he
  apply h.reflects a ha b hb c hc
  simp only [Pi.neg_apply] at he
  linear_combination -he

theorem gradient_line (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (he : Inv X Y a b) :
    tilt X Y (gradient X Y a b) c = tilt X Y (gradient X Y a b) a ↔ c ∈ line a b := by
  let t := gradient X Y a b
  have h₀ : Y b - Y a = t * (X b-X a) :=
    (div_eq_iff (sub_ne_zero.mpr he.xne.symm)).mp (show gradient X Y a b = t from rfl)
  have h₁ : c ∈ line a b ↔ (X b-X a)*(Y c-Y a) = (Y b-Y a)*(X c-X a) :=
    ⟨h.collinear _ ha _ hb _ hc,h.reflects _ ha _ hb _ hc⟩
  change tilt X Y t c = tilt X Y t a ↔ _
  rw [h₁,h₀]
  unfold tilt
  constructor
  · intro e
    linear_combination (X b-X a)*e
  intro e
  apply mul_left_cancel₀ (sub_ne_zero.mpr he.xne.symm)
  linear_combination e

theorem has_clock : ∃ time, Clock S T X Y time := by
  have hp (l : Set Point) (hl : l ∈ blocks S T X Y) :
      ∃ t : ℝ, t < 0 ∧ ∀ a ∈ pointsOn S l, ∀ b ∈ T, tilt X Y t b = tilt X Y t a ↔ b ∈ l := by
    obtain ⟨x,hx,y,hy,he,rfl⟩ := block_pair hl
    refine ⟨gradient X Y x y,(inv_iff.mp he).2,?_⟩
    intro a ha b hb
    have ht := (h.gradient_line hx hy (h.block_finite hl ha) he).mpr (mem_pointsOn.mp ha).2
    rw [ht]
    exact h.gradient_line hx hy hb he
  choose g hg he using hp
  refine ⟨fun l => if e : l ∈ blocks S T X Y then g l e else 0,h,?_,?_⟩
  · intro l hl
    simp only [dite_eq_left hl]
    exact hg l hl
  intro l hl
  simp only [dite_eq_left hl]
  exact he l hl

end ExactChart
end Orchard.Wiring

#print axioms Orchard.Wiring.Chart.end_state
#print axioms Orchard.Wiring.ExactChart.has_clock
