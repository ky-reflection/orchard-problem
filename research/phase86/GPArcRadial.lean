import research.phase86.GPLineSwitch

/-! Angular cuts along real algebraic slots. A comparison can be strict,
    weak, reversed, or an equality. The chart cut may split the window. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC Filter
open scoped Classical Topology
noncomputable section

def radial (p q : Point) := (q.2-p.2)/(q.1-p.1)
def reading (test : Prop → Prop → Prop) (v m : ℝ) := test (v < m) (m < v)
def radialTest (G : Graph) (a b : ℝ) (k : ℕ) (p : Point) (m : ℝ)
    (test : Prop → Prop → Prop) (x : ℝ) : Prop :=
  k < (G.toFibre.roots a b x).card ∧
  reading test (radial p (x,G.toFibre.slot a b k x)) m

theorem radial_lt {p : Point} {m x y : ℝ} (hx : x ≠ p.1)
    (hy : y < m*x+(p.2-m*p.1)) :
    (radial p (x,y) < m ↔ p.1 < x) ∧ (m < radial p (x,y) ↔ x < p.1) := by
  unfold radial
  simp only
  rcases hx.lt_or_gt with h|h
  · rw [div_lt_iff_of_neg (sub_neg.mpr h),lt_div_iff_of_neg (sub_neg.mpr h)]
    exact ⟨iff_of_false (by linarith) h.not_gt,iff_of_true (by linarith) h⟩
  · rw [div_lt_iff₀ (sub_pos.mpr h),lt_div_iff₀ (sub_pos.mpr h)]
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) h.not_gt⟩

theorem radial_gt {p : Point} {m x y : ℝ} (hx : x ≠ p.1)
    (hy : m*x+(p.2-m*p.1) < y) :
    (radial p (x,y) < m ↔ x < p.1) ∧ (m < radial p (x,y) ↔ p.1 < x) := by
  unfold radial
  simp only
  rcases hx.lt_or_gt with h|h
  · rw [div_lt_iff_of_neg (sub_neg.mpr h),lt_div_iff_of_neg (sub_neg.mpr h)]
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) h.not_gt⟩
  · rw [div_lt_iff₀ (sub_pos.mpr h),lt_div_iff₀ (sub_pos.mpr h)]
    exact ⟨iff_of_false (by linarith) h.not_gt,iff_of_true (by linarith) h⟩

theorem radial_stable {G : Graph} {a b x : ℝ} (k : ℕ) (p : Point) (m : ℝ)
    (test : Prop → Prop → Prop) (h : G.toFibre.Safe a b x)
    (hx : x ≠ p.1) (hg : G.f x (m*x+(p.2-m*p.1)) ≠ 0) :
    ∀ᶠ u in 𝓝 x, radialTest G a b k p m test u ↔ radialTest G a b k p m test x := by
  have side : ∀ᶠ u in 𝓝 x, u ≠ p.1 ∧ (u < p.1 ↔ x < p.1) ∧ (p.1 < u ↔ p.1 < x) := by
    rcases hx.lt_or_gt with h|h
    · filter_upwards [gt_mem_nhds h] with u hu
      change u < p.1 at hu
      exact ⟨hu.ne,iff_of_true hu h,iff_of_false hu.not_gt h.not_gt⟩
    · filter_upwards [lt_mem_nhds h] with u hu
      change p.1 < u at hu
      exact ⟨hu.ne',iff_of_false hu.not_gt h.not_gt,iff_of_true hu h⟩
  by_cases hk : k < (G.toFibre.roots a b x).card
  · have hn : G.toFibre.slot a b k x ≠ m*x+(p.2-m*p.1) := by
      intro e
      rw [← e] at hg
      exact hg (G.toFibre.mem.mp (Fibre.present hk)).2
    have hz : ContinuousAt (fun t => m*t+(p.2-m*p.1)) x := by fun_prop
    rcases hn.lt_or_gt with h₁|h₁
    · filter_upwards [h.count,side,strict_lt h hk hz h₁] with u hc hs hm
      obtain ⟨h₂,h₃⟩ := radial_lt hs.1 (m := m) hm
      obtain ⟨h₄,h₅⟩ := radial_lt hx h₁
      unfold radialTest reading
      rw [hc,h₂,h₃,h₄,h₅,hs.2.1,hs.2.2]
    · filter_upwards [h.count,side,strict_gt h hk hz h₁] with u hc hs hm
      obtain ⟨h₂,h₃⟩ := radial_gt hs.1 (m := m) hm
      obtain ⟨h₄,h₅⟩ := radial_gt hx h₁
      unfold radialTest reading
      rw [hc,h₂,h₃,h₄,h₅,hs.2.1,hs.2.2]
  · filter_upwards [h.count] with u hc
    simp [radialTest,hc,hk]

theorem radial_exceptions (G : Graph) (a b : ℝ) (k : ℕ) (p : Point) (m : ℝ) :
    ∃ E : Finset ℝ, E.card ≤ 16 ∧
    ∀ (test : Prop → Prop → Prop) (l r : ℝ), l ≤ r →
      (∀ t ∈ Set.Icc l r, t ∉ E) →
      (radialTest G a b k p m test l ↔ radialTest G a b k p m test r) := by
  obtain ⟨H,h₁,h₂⟩ := G.exceptions a b
  obtain ⟨L,h₃,h₄⟩ := affine_exceptions G m (p.2-m*p.1)
  refine ⟨insert p.1 (H ∪ L),?_,?_⟩
  · have := card_union_le H L
    have := card_insert_le p.1 (H ∪ L)
    omega
  intro test l r hl hm
  apply constant_on hl
  intro t ht
  have he := hm t ht
  simp only [mem_insert,mem_union,not_or] at he
  exact radial_stable k p m test (h₂ _ he.2.1) he.1 (h₄ _ he.2.2)

/-- A finite sample is read in nondecreasing x order on a fixed root track.
    Its ordering need not agree with angular order. -/
structure Track (q : ℕ → Point) (N : ℕ) : Prop where
  mono : Monotone (fun i => (q i).1)
  branch : ∃ (G : Graph) (a b : ℝ) (k : ℕ), ∀ i ≤ N,
    k < (G.toFibre.roots a b (q i).1).card ∧ G.toFibre.slot a b k (q i).1 = (q i).2

def flips (N : ℕ) (P : ℕ → Prop) :=
  (range N).filter (fun i => ¬(P i ↔ P (i+1)))

theorem Track.changes {q : ℕ → Point} {N : ℕ} (h : Track q N)
    (p : Point) (m : ℝ) (test : Prop → Prop → Prop) :
    (flips N (fun i => reading test (radial p (q i)) m)).card ≤ 32 := by
  obtain ⟨G,a,b,k,hq⟩ := h.branch
  obtain ⟨E,he,hcmp⟩ := radial_exceptions G a b k p m
  have hb := change_bound _ h.mono _ E (hcmp test) N
  apply le_trans _ (hb.trans (by omega : E.card * 2 ≤ 32))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  have hl := mem_range.mp hi
  apply mem_filter.mpr
  refine ⟨hi,?_⟩
  have h₁ := hq i hl.le
  have h₂ := hq (i+1) hl
  simp only [radialTest,h₁.1,h₂.1,h₁.2,h₂.2,Prod.mk.eta,true_and]
  exact hf

#print axioms radial_lt
#print axioms radial_gt
#print axioms radial_stable
#print axioms radial_exceptions
#print axioms Track.changes
end
end OrchardAudit86.GP.Arc
