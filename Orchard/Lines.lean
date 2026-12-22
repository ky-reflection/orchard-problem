import Orchard.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Affine lines, including vertical lines

A nondegenerate linear equation and the line through any two of its
distinct solutions have exactly the same real points.
-/

noncomputable section
open scoped Classical

namespace Orchard

variable {p q r : Point} {l : Set Point} {S : Finset Point} {a b c : ℝ}

@[simp] theorem mem_line : r ∈ line p q ↔ Collinear p q r := Iff.rfl

@[simp] theorem left_mem_line (p q : Point) : p ∈ line p q := by
  simp [Collinear]

@[simp] theorem right_mem_line (p q : Point) : q ∈ line p q := by
  simp [Collinear, mul_comm]

def linearLine (a b c : ℝ) : Set Point := {p | a * p.1 + b * p.2 = c}

@[simp] theorem mem_linearLine : p ∈ linearLine a b c ↔ a * p.1 + b * p.2 = c :=
  Iff.rfl

private theorem zero_iff_of_scaled {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * x = b * y) : y = 0 ↔ x = 0 := by
  constructor
  · intro hy
    rw [hy, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  · intro hx
    rw [hx, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hb

theorem linearLine_eq (hab : a ≠ 0 ∨ b ≠ 0) (hp : p ∈ linearLine a b c)
    (hq : q ∈ linearLine a b c) (h : p ≠ q) : linearLine a b c = line p q := by
  rw [mem_linearLine] at hp hq
  ext r
  rw [mem_linearLine, mem_line, Collinear, ← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  rcases hab with ha | hb
  · have h₂ : -(q.2 - p.2) ≠ 0 := by
      intro e
      have he := sub_eq_zero.mp (neg_eq_zero.mp e)
      apply h
      refine Prod.ext ?_ he.symm
      apply mul_left_cancel₀ ha
      rw [he] at hq
      exact add_right_cancel (hp.trans hq.symm)
    apply zero_iff_of_scaled ha h₂
    linear_combination (r.2 - p.2) * hq + (q.2 - r.2) * hp
  · have h₁ : q.1 - p.1 ≠ 0 := by
      intro e
      have he := sub_eq_zero.mp e
      apply h
      refine Prod.ext he.symm ?_
      apply mul_left_cancel₀ hb
      rw [he] at hq
      exact add_left_cancel (hp.trans hq.symm)
    apply zero_iff_of_scaled hb h₁
    linear_combination (p.1 - r.1) * hq + (r.1 - q.1) * hp

theorem isLine_iff_linear :
    IsLine l ↔ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l = linearLine a b c := by
  constructor
  · rintro ⟨p, q, h, rfl⟩
    have hn : p.2 - q.2 ≠ 0 ∨ q.1 - p.1 ≠ 0 := by
      by_cases e : p.2 = q.2
      · exact Or.inr (sub_ne_zero.mpr fun h₁ => h (Prod.ext h₁.symm e))
      · exact Or.inl (sub_ne_zero.mpr e)
    refine ⟨_, _, q.1*p.2-p.1*q.2, hn, (linearLine_eq hn ?_ ?_ h).symm⟩
    · rw [mem_linearLine]
      ring
    · rw [mem_linearLine]
      ring
  · rintro ⟨a, b, c, h, rfl⟩
    rcases h with ha | hb
    · let p : Point := (c/a, 0)
      let q : Point := ((c-b)/a, 1)
      have e : p ≠ q := by intro he; simpa [p, q] using congrArg Prod.snd he
      refine ⟨p, q, e, linearLine_eq (.inl ha) ?_ ?_ e⟩
      · simp [p, mul_div_cancel₀ _ ha]
      · simp [q, mul_div_cancel₀ _ ha]
    · let p : Point := (0, c/b)
      let q : Point := (1, (c-a)/b)
      have e : p ≠ q := by intro he; simpa [p, q] using congrArg Prod.fst he
      refine ⟨p, q, e, linearLine_eq (.inr hb) ?_ ?_ e⟩
      · simp [p, mul_div_cancel₀ _ hb]
      · simp [q, mul_div_cancel₀ _ hb]

/-- Two distinct members determine any genuine affine line uniquely. -/
theorem line_unique (hl : IsLine l) (hp : p ∈ l) (hq : q ∈ l) (h : p ≠ q) :
    l = line p q := by
  obtain ⟨a, b, c, hn, rfl⟩ := isLine_iff_linear.mp hl
  exact linearLine_eq hn hp hq h

@[simp] theorem mem_pointsOn : p ∈ pointsOn S l ↔ p ∈ S ∧ p ∈ l :=
  Finset.mem_filter

theorem mem_lines : l ∈ lines S ↔ IsLine l ∧ 2 ≤ (pointsOn S l).card := by
  constructor
  · intro h
    obtain ⟨⟨p, q⟩, hn, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hn
    exact ⟨⟨p, q, hne, rfl⟩, Finset.one_lt_card.mpr
      ⟨p, mem_pointsOn.mpr ⟨hp, left_mem_line _ _⟩, q,
       mem_pointsOn.mpr ⟨hq, right_mem_line _ _⟩, hne⟩⟩
  · rintro ⟨hl, hc⟩
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hc
    rw [mem_pointsOn] at hp hq
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr
      ⟨hp.1, hq.1, hne⟩, (line_unique hl hp.2 hq.2 hne).symm⟩

theorem mem_linesOfSize {m : ℕ} (hm : 2 ≤ m) :
    l ∈ linesOfSize S m ↔ IsLine l ∧ (pointsOn S l).card = m := by
  simp only [linesOfSize, Finset.mem_filter, mem_lines]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hm⟩, h.2⟩⟩

@[simp] theorem mem_tripleLines :
    l ∈ tripleLines S ↔ IsLine l ∧ (pointsOn S l).card = 3 :=
  mem_linesOfSize (by decide)

@[simp] theorem mem_ordinaryLines :
    l ∈ ordinaryLines S ↔ IsLine l ∧ (pointsOn S l).card = 2 :=
  mem_linesOfSize (by decide)

theorem mem_highLines :
    l ∈ highLines S ↔ IsLine l ∧ 4 ≤ (pointsOn S l).card := by
  simp only [highLines, Finset.mem_filter, mem_lines]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans (by decide) h.2⟩, h.2⟩⟩

end Orchard

#print axioms Orchard.isLine_iff_linear
#print axioms Orchard.line_unique
#print axioms Orchard.mem_lines
#print axioms Orchard.mem_tripleLines
