import research.translation.ProjectionOrder

/-!
Disagreement on the common domain of two partial projections.
Two unrelated certified anchor arrows of equal step may be used.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Projection
open Gluing
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S U : Finset Point} {p x y z a b d e t r : Point} {D : Run}

def pull (S : Finset Point) (a : Point) (E : Finset Point) :=
  S.filter fun x => ∃ y ∈ E, Regular S a x y

theorem pull_le (S : Finset Point) (a : Point) (E : Finset Point) :
    (pull S a E).card ≤ E.card :=
  mate_bound (S := S) a fun _ h => (mem_filter.mp h).2

def disagree (S : Finset Point) (a b d e : Point) :=
  S.filter fun x => ∃ y z t r, Regular S x a t ∧ Regular S y b t ∧
    Regular S x d r ∧ Regular S z e r ∧ y ≠ z

def failures (S : Finset Point) (q : ℕ → Point) (i : ℕ) :=
  disagree S (q i) (q (i+1)) (q (i+1)) (q (i+2))

def changes (S : Finset Point) (q : ℕ → Point) (m : ℕ) :=
  ∑ i ∈ range (m-2), (failures S q i).card

-- In particular all five variable points may be external to U.
theorem witness (c : ArrangementRuns S) (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (ha : Parallel S U a b d e)
    (h₁ : Regular S x a t) (h₂ : Regular S y b t)
    (h₃ : Regular S x d r) (h₄ : Regular S z e r) (hne : y ≠ z) :
    let E := heavy c U.card
    x ∈ E ∨ t ∈ E ∨ y ∈ E ∨ r ∈ E ∨ z ∈ E := by
  obtain ⟨C,_,hc⟩ := hs.cover hu
  dsimp only
  by_contra! h
  have ok : ∀ v ∈ ({x,t,y,r,z} : Finset Point), v ∈ S ∧ v ∉ heavy c U.card := by
    simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl|rfl|rfl|rfl)
    exacts [⟨h₁.p_mem,h.1⟩,⟨h₁.r_mem,h.2.1⟩,⟨h₂.p_mem,h.2.2.1⟩,
      ⟨h₃.r_mem,h.2.2.2.1⟩,⟨h₄.p_mem,h.2.2.2.2⟩]
  obtain ⟨V,hv,hi,hv'⟩ := gather c hu (hc.trans (smoothSet_subset _ _)) _ ok
  simp only [insert_subset_iff,singleton_subset_iff] at hv'
  obtain ⟨hx,ht,hy,hr,hz⟩ := hv'
  have k := ha.mono hi
  obtain ⟨ha',hb,hd,he⟩ := k.ends
  have l : Parallel S V a b y x := .bridge ha' hb hy hx ht h₁.swap h₂.swap
  have j : Parallel S V d e z x := .bridge hd he hz hx hr h₃.swap h₄.swap
  obtain ⟨T,_,_,map⟩ := global_shift hs hv ha' hb
  exact hne (T.injective ((map _ _ l).trans (map _ _ (k.trans j)).symm))

theorem pair_bound (c : ArrangementRuns S) (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (ha : Parallel S U a b d e) :
    (disagree S a b d e).card ≤ 5 * (heavy c U.card).card := by
  let E := heavy c U.card
  let bad := fun v => pull S v
  have sub : disagree S a b d e ⊆ E ∪ bad a E ∪ bad a (bad b E) ∪ bad d E ∪ bad d (bad e E) := by
    intro x hx
    obtain ⟨hx,y,z,t,r,h₁,h₂,h₃,h₄,hn⟩ := mem_filter.mp hx
    simp only [mem_union]
    have mem {u v w : Point} {F : Finset Point} (h : Regular S u v w) (hw : w ∈ F) :
        u ∈ bad v F := mem_filter.mpr ⟨h.p_mem,w,hw,h.swap⟩
    rcases witness c hs hu ha h₁ h₂ h₃ h₄ hn with h|h|h|h|h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr (mem h₁ h))))
    · exact .inl (.inl (.inr (mem h₁ (mem h₂.swap.swap_last.swap h))))
    · exact .inl (.inr (mem h₃ h))
    exact .inr (mem h₃ (mem h₄.swap.swap_last.swap h))
  have hb (v : Point) (F : Finset Point) : (bad v F).card ≤ F.card := pull_le S v F
  apply (card_le_card sub).trans
  change _ ≤ 5 * E.card
  have add (F G : Finset Point) (n : ℕ) (h : F.card ≤ n) (k : G.card ≤ E.card) :
      (F ∪ G).card ≤ n + E.card := (card_union_le _ _).trans (Nat.add_le_add h k)
  have h₁ := add E _ _ le_rfl (hb a E)
  have h₂ := add _ _ _ h₁ ((hb a _).trans (hb b E))
  have h₃ := add _ _ _ h₂ (hb d E)
  have h₄ := add _ _ _ h₃ ((hb d _).trans (hb e E))
  omega

theorem uniform (c : ArrangementRuns S) (hs : Seed S p D) (hu : Grown S (D.region p) U)
    (ha : Parallel S U a b d e) :
    8 * (U.card : ℤ) * (disagree S a b d e).card ≤ 45 * total c.system.pivots Pivot.charge := by
  have h : ((disagree S a b d e).card : ℤ) ≤ 5 * (heavy c U.card).card := by
    exact_mod_cast pair_bound c hs hu ha
  have k := Int.mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ 8 * U.card by positivity)
  linarith only [k,cost_cap c U.card]

theorem chain (c : ArrangementRuns S) (hs : Seed S p D) (hu : Grown S (D.region p) U)
    {q : ℕ → Point} {m : ℕ}
    (steps : ∀ i, i+2 < m → Parallel S U (q i) (q (i+1)) (q (i+1)) (q (i+2))) :
    changes S q m ≤ (m-2) * (5 * (heavy c U.card).card) := by
  unfold changes
  have h := sum_le_sum (s := range (m-2)) fun i hi =>
    pair_bound c hs hu (steps i (by have := mem_range.mp hi; omega))
  rw [sum_const,card_range,smul_eq_mul] at h
  exact h

theorem run_size (hs : Seed S p D) : (D.region p).card = 2*D.m+3 := by
  rw [Run.region,card_union_of_disjoint hs.valid.row_disjoint,hs.valid.card,hs.valid.rows_card]

theorem variation (c : ArrangementRuns S) (hs : Seed S p D) :
    16 * (changes S D.q D.m : ℤ) ≤ 45 * total c.system.pivots Pivot.charge := by
  have hb := chain c hs Grown.start (q := D.q) (m := D.m)
    (fun i hi => (hs.first_step (i := i) (by omega)).symm.trans (hs.first_step (i := i+1) hi))
  have he := cost_cap c (D.region p).card
  have hlo : 2*(D.m-2) ≤ (D.region p).card := by rw [run_size hs]; omega
  have ht : 2 * changes S D.q D.m ≤ 5 * (D.region p).card * (heavy c (D.region p).card).card := by
    nlinarith only [hb,Nat.mul_le_mul_right (heavy c (D.region p).card).card hlo]
  have ht' : 2 * (changes S D.q D.m : ℤ) ≤ 5 * (D.region p).card * (heavy c (D.region p).card).card := by
    exact_mod_cast ht
  linarith only [ht',he]

theorem real_variation (hs : Seed S p D) (hsp : Dual.Spans S) (hl : maxLine S + 6 < S.card) :
    16 * changes S D.q D.m + 12960 + 4050 * (highPoints S).card + 990 * richCost S ≤
      4050 * defects S := by
  obtain ⟨c,_,hc⟩ := Votes.real_budget hsp hl
  have := variation c hs
  omega

-- Select directly from the witnessed real arrangement. This step uses
-- the old incidence score, without calling the majority or big-run theorem.
open Votes in
theorem linear (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ D.Traced S p ∧ S.card < 56*D.m ∧
      16 * changes S D.q D.m + 12960 ≤ 4050 * defects S := by
  let k := 2*(S.card/32)+3
  obtain ⟨M,h₁,h₂,h₃,h₄,h₅,h₆⟩ := parameters hn rfl (show k = _ from rfl)
  obtain ⟨hsp,hL⟩ := initial hn hd
  obtain ⟨c,hw,hc⟩ := real_budget hsp hL
  have hgap := force_gap hd (by unfold k at *; omega) h₃ h₄ h₅ hn
  have hmany : ¬ Sparse c k M := by
    intro h
    have h₇ := sparse_bound c hw (k := k) (t := S.card/32) rfl h₁ h₂ h
    have h₈ := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg (Limit k (S.card/32) M))
    unfold Votes.Gap at hgap
    linarith only [h₇,h₈,hgap]
  unfold Sparse at hmany
  push Not at hmany
  obtain ⟨p,hp,D,hD,F,hf,hl,hm⟩ := hmany
  have hv := c.valid p hp D hD
  have hs : Seed S p D := ⟨hv,⟨F,hf.1,hl⟩,hv.row_smooth hf hl⟩
  refine ⟨p,D,hs,(hw p hp D hD).2,?_,?_⟩
  · have hh := sum_le_sum (s := D.partners) fun x _ =>
      ((price k).small (c.reciprocal p D x)).trans_eq (cap k)
    rw [sum_const,smul_eq_mul,hv.card] at hh
    by_contra! h
    nlinarith only [h₆,hm,hh,Nat.mul_le_mul_left k h]
  have := variation c hs
  omega

#print axioms pair_bound
#print axioms uniform
#print axioms variation
#print axioms real_variation
#print axioms linear

end Orchard.RealRows.Projection
