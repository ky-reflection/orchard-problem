import research.translation.ProjectionDisagreement
import research.translation.VoteRaw
import research.translation.VoteMajority

/-!
A single inverse shift simultaneously approximates the entire row.
Abstentions and wrong results both count as errors.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Projection
open Gluing
open OrchardTail (Pivot)
open OrchardLosses (total)
variable {S : Finset Point} {p a b x : Point} {D : Run} {T : Equiv.Perm Point}
  {q : ℕ → Point} {i : ℕ}

def errors (S : Finset Point) (q : ℕ → Point) (T : Equiv.Perm Point) (i : ℕ) :=
  S.filter fun x => ¬ test S q x (T x) i

def distance (S : Finset Point) (q : ℕ → Point) (m : ℕ) (T : Equiv.Perm Point) :=
  ∑ i ∈ range (m-1), (errors S q T i).card

def holes (S : Finset Point) (a : Point) := 1 + defectDegree S a

theorem absent (ha : a ∈ S) : (Votes.miss S S a).card ≤ holes S a := by
  simpa [holes] using Votes.miss_le (Subset.refl S) ha

-- For one anchor arrow only three variable positions can hit E.
theorem column {E : Finset Point} (ha : q i ∈ S) (hb : q (i+1) ∈ S)
    (ht : ∀ x t y, Regular S x (q i) t → Regular S y (q (i+1)) t →
      x ∉ E → t ∉ E → y ∉ E → T x = y) :
    (errors S q T i).card ≤ 3*E.card + holes S (q i) + holes S (q (i+1)) := by
  let A := Votes.miss S S (q i)
  let B := Votes.miss S S (q (i+1))
  let f := pull S (q i)
  let g := pull S (q (i+1))
  have sub : errors S q T i ⊆ E ∪ f E ∪ f (g E) ∪ A ∪ f B := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    by_contra h
    simp only [mem_union,not_or] at h
    obtain ⟨⟨⟨⟨he,hf⟩,hg⟩,hA⟩,hB⟩ := h
    have h₁ : ∃ t ∈ S, Regular S (q i) x t :=
      by_contra fun h => hA (mem_filter.mpr ⟨hx,h⟩)
    obtain ⟨t,ht',hr⟩ := h₁
    have pre {K : Finset Point} (h : x ∉ f K) : t ∉ K :=
      fun hk => h (mem_filter.mpr ⟨hx,t,hk,hr⟩)
    have h₂ : ∃ y ∈ S, Regular S (q (i+1)) t y :=
      by_contra fun h => pre hB (mem_filter.mpr ⟨ht',h⟩)
    obtain ⟨y,_,hs⟩ := h₂
    have hy : y ∉ E := fun h => pre hg (mem_filter.mpr ⟨ht',y,h,hs⟩)
    have hlast := hs.swap_last.swap
    apply hn
    rw [ht _ _ _ hr.swap hlast he (pre hf) hy]
    exact ⟨t,hr.swap,hlast⟩
  have h₁ : (f E).card ≤ E.card := pull_le _ _ _
  have h₂ : (f (g E)).card ≤ E.card := (pull_le _ _ _).trans (pull_le _ _ _)
  have h₃ : A.card ≤ holes S (q i) := absent ha
  have h₄ : (f B).card ≤ holes S (q (i+1)) := (pull_le _ _ _).trans (absent hb)
  apply (card_le_card sub).trans
  have := card_union_le E (f E)
  have := card_union_le (E ∪ f E) (f (g E))
  have := card_union_le (E ∪ f E ∪ f (g E)) A
  have := card_union_le (E ∪ f E ∪ f (g E) ∪ A) (f B)
  omega

theorem sync (c : ArrangementRuns S) (hs : Seed S p D) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T p = D.u ∧
      ∀ i, i+1 < D.m → T (D.q (i+1)) = D.q i ∧
        (errors S D.q T i).card ≤ 3*(heavy c (D.region p).card).card +
          holes S (D.q i) + holes S (D.q (i+1)) := by
  let E := heavy c (D.region p).card
  obtain ⟨C,hc⟩ := hs.support
  have hsub := hc.trans (smoothSet_subset S C.F)
  obtain ⟨V,hv,hi,hV⟩ := gather c (Grown.start (S := S) (A := D.region p)) hsub
    (S \ E) (fun _ hx => mem_sdiff.mp hx)
  have hmem {x : Point} (hx : x ∈ S) (he : x ∉ E) : x ∈ V := hV (mem_sdiff.mpr ⟨hx,he⟩)
  have hu : D.u ∈ V := hi (mem_union_right _ (by simp [Run.rows]))
  have hp : p ∈ V := hi (mem_union_right _ (by simp [Run.rows]))
  obtain ⟨R,hR,hr,map⟩ := global_shift hs hv hu hp
  have hon : S.image R = S := eq_of_subset_of_card_le (image_subset_iff.mpr hR)
    (by rw [card_image_of_injective _ R.injective])
  refine ⟨R.symm,?_,R.symm_apply_eq.mpr hr.symm,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ S.image R by rwa [hon])
    simpa
  intro i h
  have step := (hs.first_step h).mono hi
  have ha := step.ends.2.2.1
  have hb := step.ends.2.2.2
  refine ⟨R.symm_apply_eq.mpr (map _ _ step).symm,?_⟩
  refine column (hs.valid.central i (by omega)).q_mem (hs.valid.central _ h).q_mem ?_
  intro x t y h₁ h₂ hx ht hy
  apply R.symm_apply_eq.mpr
  exact (map _ _ (step.trans (.bridge ha hb (hmem h₂.p_mem hy) (hmem h₁.p_mem hx)
    (hmem h₁.r_mem ht) h₁.swap h₂.swap))).symm

#print axioms sync
private theorem hole_sum {m : ℕ} (hq : Set.InjOn q ↑(range m))
    (hs : ∀ j, j < m → q j ∈ S) :
    ∑ j ∈ range m, holes S (q j) ≤ S.card + 2 * defects S := by
  have sub : (range m).image q ⊆ S :=
    image_subset_iff.mpr fun j hj => hs j (mem_range.mp hj)
  have h := sum_le_sum_of_subset (f := holes S) sub
  rw [sum_image hq] at h
  apply h.trans
  simp [holes,sum_add_distrib,sum_defectDegree]

theorem row (c : ArrangementRuns S) (hs : Seed S p D) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T p = D.u ∧
      (∀ i, i+1 < D.m → T (D.q (i+1)) = D.q i) ∧
      16 * (distance S D.q D.m T : ℤ) ≤ 27 * total c.system.pivots Pivot.charge +
        32 * ((S.card : ℤ) + 2 * defects S) := by
  obtain ⟨R,hR,hr,hm⟩ := sync c hs
  refine ⟨R,hR,hr,fun i hi => (hm i hi).1,?_⟩
  have h₁ : ∑ i ∈ range (D.m-1), holes S (D.q i) ≤ S.card + 2 * defects S := by
    apply hole_sum
    · intro i hi j hj he
      simp only [coe_range,Set.mem_Iio] at hi hj
      exact by_contra fun hn => hs.valid.q_ne (by omega) (by omega) hn he
    exact fun i hi => (hs.valid.central i (by omega)).q_mem
  have h₂ : ∑ i ∈ range (D.m-1), holes S (D.q (i+1)) ≤ S.card + 2 * defects S := by
    apply hole_sum (q := fun i => D.q (i+1))
    · intro i hi j hj he
      simp only [coe_range,Set.mem_Iio] at hi hj
      exact by_contra fun hn => hs.valid.q_ne (i := i+1) (j := j+1)
        (by omega) (by omega) (by omega) he
    exact fun i hi => (hs.valid.central (i+1) (by omega)).q_mem
  have h₃ := sum_le_sum (s := range (D.m-1)) fun i hi =>
    (hm i (by have := mem_range.mp hi; omega)).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at h₃
  have hlo : 2*(D.m-1) ≤ (D.region p).card := by rw [run_size hs]; omega
  have h₄ : 2 * distance S D.q D.m R ≤
      3 * (D.region p).card * (heavy c (D.region p).card).card +
      4 * (S.card + 2 * defects S) := by
    unfold distance
    nlinarith only [h₁,h₂,h₃,Nat.mul_le_mul_right (heavy c (D.region p).card).card hlo]
  have h₅ : 2 * (distance S D.q D.m R : ℤ) ≤
      3 * (D.region p).card * (heavy c (D.region p).card).card +
      4 * (S.card + 2 * (defects S : ℤ)) := by exact_mod_cast h₄
  linarith only [h₅,cost_cap c (D.region p).card]

-- Confirmation follows when the same output works in both columns.
theorem lost_le (S : Finset Point) (q : ℕ → Point) (m : ℕ) (T : Equiv.Perm Point) :
    ∑ i ∈ range (m-2), (lost S q i).card ≤ 2 * distance S q m T := by
  have hl (i : ℕ) : (lost S q i).card ≤
      (errors S q T i).card + (errors S q T (i+1)).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    by_cases h : test S q x (T x) i
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,fun h' =>
        hne ((adjacent_votes i).mpr ⟨_,h,h'⟩)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  apply (sum_le_sum (fun i _ => hl i)).trans
  rw [sum_add_distrib,two_mul]
  apply Nat.add_le_add
  · exact sum_le_sum_of_subset (range_mono (by omega))
  have hi : (range (m-2)).image (fun i => i+1) ⊆ range (m-1) :=
    image_subset_iff.mpr fun i h => mem_range.mpr (by have := mem_range.mp h; omega)
  have h := sum_le_sum_of_subset (f := fun i => (errors S q T i).card) hi
  rwa [sum_image (by intro i _ j _ he; exact Nat.succ.inj he)] at h

theorem simultaneous_linear (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ p D, Seed S p D ∧ D.Traced S p ∧ S.card < 56*D.m ∧
      16 * changes S D.q D.m + 12960 ≤ 4050 * defects S ∧
      ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T p = D.u ∧ T p ≠ p ∧
        (∀ i, i+1 < D.m → T (D.q (i+1)) = D.q i) ∧
        16 * distance S D.q D.m T + 7776 ≤ 32 * S.card + 2494 * defects S ∧
        (∑ i ∈ range (D.m-2), (lost S D.q i).card) < 316 * S.card := by
  obtain ⟨p,D,hs,htr,hm,hd'⟩ := linear hn hd
  obtain ⟨hsp,hl⟩ := Votes.initial hn hd
  obtain ⟨c,_,hc⟩ := Votes.real_budget hsp hl
  obtain ⟨R,hR,hr,ha,hb⟩ := row c hs
  refine ⟨p,D,hs,htr,hm,hd',R,hR,hr,?_,ha,by omega,?_⟩
  · intro he
    have hk := hs.valid.rows_card
    rw [hr] at he
    simp [Run.rows,he] at hk
    have := card_insert_le p {D.v}
    rw [card_singleton] at this
    omega
  have := lost_le S D.q D.m R
  omega

#print axioms row
#print axioms lost_le
#print axioms simultaneous_linear

end Orchard.RealRows.Projection
