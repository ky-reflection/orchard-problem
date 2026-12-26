import research.phase86.GPArcRadial

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

theorem combine_flips (N : ℕ) (P Q : ℕ → Prop) (f : Prop → Prop → Prop) :
    (flips N (fun i => f (P i) (Q i))).card ≤
      (flips N P).card + (flips N Q).card := by
  apply le_trans _ (card_union_le (flips N P) (flips N Q))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  by_cases hp : P i ↔ P (i+1)
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,fun hq => hne (by simp only [hp,hq])⟩))
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,hp⟩))

/-- A closed angular window is either an ordinary interval or the union
of two end intervals. Its endpoints need not differ. -/
def angleWindow (wrap : Bool) (l r v : ℝ) : Prop :=
  if wrap then l ≤ v ∨ v ≤ r else l ≤ v ∧ v ≤ r

theorem Track.window_changes {q : ℕ → Point} {N : ℕ} (h : Track q N)
    (p : Point) (l r : ℝ) (wrap : Bool) :
    (flips N (fun i => angleWindow wrap l r (radial p (q i)))).card ≤ 64 := by
  have h₁ : (flips N (fun i => l ≤ radial p (q i))).card ≤ 32 := by
    simpa only [reading,not_lt] using h.changes p l (fun x _ => ¬x)
  have h₂ : (flips N (fun i => radial p (q i) ≤ r)).card ≤ 32 := by
    simpa only [reading,not_lt] using h.changes p r (fun _ y => ¬y)
  exact (combine_flips N _ _ (fun x y => if wrap then x ∨ y else x ∧ y)).trans
    (Nat.add_le_add h₁ h₂)

def gap (a b : ℕ) := (a-b)+(b-a)

def angleRank (D : Finset ℝ) (v : ℝ) : ℕ := (D.filter fun d => d < v).card

theorem rank_gap (D : Finset ℝ) (u v : ℝ) :
    gap (angleRank D u) (angleRank D v) ≤
      (D.filter fun d => ¬ (d < u ↔ d < v)).card := by
  let Z := D.filter fun d => ¬(d < u ↔ d < v)
  have dir (x y : ℝ) (h : ∀ d ∈ D, ¬(d < x ↔ d < y) → d ∈ Z) :
      angleRank D x ≤ angleRank D y + Z.card := by
    apply le_trans _ (card_union_le (D.filter fun d => d < y) Z)
    apply card_le_card
    intro d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    by_cases hy : d < y
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,hy⟩)
    exact mem_union_right _ (h d hd (fun e => hy (e.mp hx)))
  have a := dir u v (fun _ h e => mem_filter.mpr ⟨h,e⟩)
  have b := dir v u (fun _ h e => mem_filter.mpr ⟨h,fun r => e r.symm⟩)
  change gap (angleRank D u) (angleRank D v) ≤ Z.card
  unfold gap
  omega

theorem Track.total_motion {q : ℕ → Point} {N : ℕ} (h : Track q N)
    (p : Point) (D : Finset ℝ) :
    (∑ i ∈ range N, gap (angleRank D (radial p (q i)))
      (angleRank D (radial p (q (i+1))))) ≤ 32 * D.card := by
  apply (sum_le_sum (fun i _ => rank_gap D (radial p (q i)) (radial p (q (i+1))))).trans
  have hc (d : ℝ) (_ : d ∈ D) :
      ((range N).filter (fun i => ¬ (d < radial p (q i) ↔ d < radial p (q (i+1))))).card ≤ 32 :=
    h.changes p d (fun _ y => y)
  have bound := sum_le_sum hc
  simp only [card_filter,sum_const,smul_eq_mul] at bound ⊢
  rw [sum_comm,Nat.mul_comm]
  exact bound

#print axioms combine_flips
#print axioms Track.window_changes
#print axioms rank_gap
#print axioms Track.total_motion
end
end OrchardAudit86.GP.Arc
