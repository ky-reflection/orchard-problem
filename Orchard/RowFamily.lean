import Orchard.RealRows
import triples.orchard_reduction

/-!
# One incidence family across all comparison prices

The reference size can exceed the number of original points. The labels,
columns and incidence entries do not depend on that size or on the band.
For the late bands, the largest row is chosen once even in a tie. The
remaining geometric obligation is an estimate on signed contributions
and a profile for each strictly positive contribution.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows

open OrchardRange (Band Frame Profile SumsFor covering profiles bands pay need)
open OrchardIncidence (Family Bill Bills Removal)
open OrchardLosses (total)

variable {S : Finset Point} {d : ℕ} {N : ℤ}

def family (hd : 10 ≤ d) (hN : (S.card : ℤ) ≤ N) : Family N where
  α := Label S d
  β := Point
  C := indices S d
  P := S.toList
  a := size
  m := mark
  matrix := matrix S d
  large := fun A _ => large hd A
  size := by rwa [Finset.length_toList]

theorem family_columns (hd : 10 ≤ d) (hN : (S.card : ℤ) ≤ N) :
    (family hd hN).P.length = S.card :=
  S.length_toList

theorem family_mark_iff (hd : 10 ≤ d) (hN : (S.card : ℤ) ≤ N)
    (A : Label S d) (p : Point) :
    (family hd hN).m A p = 1 ↔
      p ∈ S ∧ (equation A).value p.1 p.2 = 0 ∧ (equation A).smooth p :=
  mark_iff A p

theorem bills {allowed : List Profile → Band → Prop} (hd : 10 ≤ d)
    (hN : (S.card : ℤ) ≤ N)
    (h : ∀ ps b, allowed ps b → Bill (indices S d) size ps N b) :
    Bills N allowed :=
  ⟨family hd hN, h⟩

theorem paid {allowed : List Profile → Band → Prop} (hd : 10 ≤ d)
    (hN : (S.card : ℤ) ≤ N)
    (h : ∀ ps b, allowed ps b → Bill (indices S d) size ps N b) :
    ∃ T c : ℤ, 0 ≤ T ∧ 0 < c ∧ ∀ ps b, allowed ps b → SumsFor ps N T c b :=
  OrchardIncidence.paid (bills hd hN h)

theorem largest_pos (h : 0 < largest S d) : (labels S d).Nonempty := by
  by_contra he
  rw [largest_empty (Finset.not_nonempty_iff_eq_empty.mp he)] at h
  exact Nat.lt_irrefl _ h

/-- Fix a single maximizer without imposing a global order on equations. -/
def primary (h : 0 < largest S d) : Label S d :=
  Classical.choose (largest_attained (largest_pos h))

theorem primary_size (h : 0 < largest S d) : size (primary h) = (largest S d : ℤ) :=
  congrArg Nat.cast (Classical.choose_spec (largest_attained (largest_pos h)))

/-- Keep the actual order of the labels when discarding a largest row. -/
def remaining (S : Finset Point) (d cut : ℕ) : List (Label S d) :=
  if h : cut < largest S d then
    (indices S d).erase (primary (Nat.zero_le cut |>.trans_lt h))
  else indices S d

theorem remaining_sublist (S : Finset Point) (d cut : ℕ) :
    (remaining S d cut).Sublist (indices S d) := by
  unfold remaining
  split
  · exact List.erase_sublist
  · exact List.Sublist.refl _

theorem remaining_size {cut : ℕ} (h : cut < largest S d)
    {A : Label S d} (hA : A ∈ remaining S d cut) :
    size A + (largest S d : ℤ) ≤ (S.card : ℤ) + 9 := by
  rw [remaining, dite_eq_left h] at hA
  have hne := ((rows S d).labels.mem_erase_iff.mp hA).1
  rw [← primary_size (Nat.zero_le cut |>.trans_lt h)]
  exact sum_sizes_le hne

/-- The test for an eligible band supplies the removal inequalities
    with the reference size. The removed row uses its actual size. -/
theorem removal {f : Frame} {b : Band} (hc : 17 ≤ f.cut) (hn : N ≤ f.last)
    (hb : OrchardRange.eligible f (OrchardRange.index f (largest S d)) b = true) :
    Removal (indices S d) (remaining S d f.cut) size N b := by
  unfold OrchardRange.eligible at hb
  split at hb
  · contradiction
  split at hb
  · contradiction
  split at hb
  · contradiction
  by_cases h : f.cut < largest S d
  · have hpos : 0 < largest S d := by omega
    rw [OrchardRange.index, ite_eq_right (by omega : ¬ largest S d ≤ f.cut),
      ite_eq_right (Nat.ne_of_gt hpos), Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hl,hu,_,hs⟩,_⟩ := hb
    rw [remaining, dite_eq_left h]
    refine Or.inr ⟨by omega, by omega, primary hpos,
      List.perm_cons_erase (mem_indices _), ?_⟩
    rwa [primary_size]
  · rw [OrchardRange.index, ite_eq_left (by omega : largest S d ≤ f.cut),
      ite_eq_left rfl, decide_eq_true_eq] at hb
    rw [remaining, dite_eq_right h]
    exact Or.inl ⟨hb.1, List.Perm.refl _⟩

/-- Signed contributions may be negative. A profile is required only
    for a retained label whose contribution is strictly positive. -/
def Contributions (R : List (Label S d)) (ps : List Profile) (N : ℤ) (b : Band) : Prop :=
  ∃ q : Label S d → ℤ, need b N ≤ total R q ∧
    ∀ A ∈ R, 0 < q A → ∃ p ∈ ps, p.a = size A ∧ size A ≤ b.top ∧ q A ≤ pay b p

private theorem positive_only {α : Type} (R : List α) (q : α → ℤ) :
    total R q ≤ total (R.filter fun A => decide (0 < q A)) q := by
  induction R with
  | nil => exact le_rfl
  | cons A R ih =>
    rw [List.filter_cons, OrchardIncidence.cons_sum]
    split
    · rw [OrchardIncidence.cons_sum]
      omega
    · rename_i h
      rw [decide_eq_true_eq] at h
      omega

theorem bill {R : List (Label S d)} {ps : List Profile} {b : Band}
    (hr : Removal (indices S d) R size N b) (h : Contributions R ps N b) :
    Bill (indices S d) size ps N b := by
  obtain ⟨q,hq,hp⟩ := h
  let L := R.filter fun A => decide (0 < q A)
  have hw (A : Label S d) :
      ∃ p : Profile, A ∈ L → p ∈ ps ∧ p.a = size A ∧ size A ≤ b.top ∧ q A ≤ pay b p := by
    by_cases ha : A ∈ L
    · obtain ⟨hm,hpos⟩ := List.mem_filter.mp ha
      obtain ⟨p,hs⟩ := hp A hm (of_decide_eq_true hpos)
      exact ⟨p,fun _ => hs⟩
    · exact ⟨⟨0,0,[]⟩,fun ha' => False.elim (ha ha')⟩
  let f := fun A => Classical.choose (hw A)
  have hf A ha := Classical.choose_spec (hw A) ha
  refine ⟨R,L,f,hr,List.filter_sublist,?_,?_⟩
  · intro A ha
    obtain ⟨hm,he,ht,hle⟩ := hf A ha
    exact ⟨hm,he,ht,lt_of_lt_of_le (of_decide_eq_true (List.mem_filter.mp ha).2) hle⟩
  · exact (hq.trans (positive_only R q)).trans
      (OrchardLosses.total_le L fun A ha => (hf A ha).2.2.2)

private theorem cut_lower (N : ℤ) : 17 ≤ (covering N).cut := by
  unfold covering
  split <;> repeat' first | split | decide

/-- The same smooth rows furnish every required late band, conditional
    on the cap and the stated local estimates for the remaining rows. -/
theorem late (hd : 10 ≤ d) (hN : (S.card : ℤ) ≤ N) (lo : 283 ≤ N) (hi : N ≤ 1399)
    (cap : largest S d ≤ (covering N).cap)
    (h : ∀ b ∈ bands, OrchardRange.eligible (covering N)
      (OrchardRange.index (covering N) (largest S d)) b = true →
      Contributions (remaining S d (covering N).cut) profiles N b) :
    OrchardIncidence.late N := by
  refine ⟨largest S d,cap,bills hd hN ?_⟩
  rintro ps b ⟨rfl,hm,hb⟩
  exact bill (removal (cut_lower N) (OrchardRange.cover_bounds N lo hi).2.2 hb) (h b hm hb)

/-- In the 282–1399 interval all the comparison estimates cannot hold
    together under the stated cap. The reference used at 282 is 283. -/
theorem late_exclusion (hd : 10 ≤ d) (lo : 282 ≤ S.card) (hi : S.card ≤ 1399)
    (cap : largest S d ≤ (covering (max (S.card : ℤ) 283)).cap)
    (h : ∀ b ∈ bands, OrchardRange.eligible (covering (max (S.card : ℤ) 283))
      (OrchardRange.index (covering (max (S.card : ℤ) 283)) (largest S d)) b = true →
      Contributions (remaining S d (covering (max (S.card : ℤ) 283)).cut)
        profiles (max (S.card : ℤ) 283) b) :
    False := by
  apply OrchardIncidence.exclude_matrix_267 (S.card : ℤ) (by omega)
  unfold OrchardIncidence.FromMatrix
  rw [ite_eq_right (by omega : ¬ (S.card : ℤ) ≤ 269),
    ite_eq_right (by omega : ¬ (S.card : ℤ) ≤ 281),
    ite_eq_left (by omega : (S.card : ℤ) ≤ 1399)]
  exact late hd (le_max_left _ _) (le_max_right _ _) (by omega) cap h

end Orchard.RealRows

#print axioms Orchard.RealRows.family
#print axioms Orchard.RealRows.family_mark_iff
#print axioms Orchard.RealRows.paid
#print axioms Orchard.RealRows.remaining_size
#print axioms Orchard.RealRows.removal
#print axioms Orchard.RealRows.bill
#print axioms Orchard.RealRows.late
#print axioms Orchard.RealRows.late_exclusion
