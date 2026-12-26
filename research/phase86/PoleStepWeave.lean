import research.phase86.PoleStepCross

/-! All radius-H rows are forced into a single coherent sum grid by the
four local offset incidences. The grid is constructed from transverse runs,
not imposed as a coherence hypothesis. -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section

variable {S : Finset Point} {p q : Point} {h : ℕ}

theorem along_interval (f : ℤ → Prop) (h : ℕ) (hz : f 0)
    (hs : ∀ i, Within h i → Within h (i+1) → (f i ↔ f (i+1))) :
    ∀ i, Within h i → f i := by
  have aux (n : ℕ) : ∀ i : ℤ, Within h i → i.natAbs ≤ n → f i := by
    induction n with
    | zero =>
      intro i _ hi
      rwa [show i = 0 by omega]
    | succ n ih =>
      intro i hi hn
      rcases lt_trichotomy i 0 with he|he|he
      · exact (hs i hi (by unfold Within at *; omega)).mpr
          (ih (i+1) (by unfold Within at *; omega) (by omega))
      · rwa [he]
      · have hpre : Within h (i-1) := by unfold Within at *; omega
        have hz' := (hs _ hpre (by simpa using hi)).mp (ih _ hpre (by omega))
        simpa using hz'
  exact fun i hi => aux i.natAbs i hi le_rfl

structure Rows (seed : Arm S q p (h+1)) where
  row : ∀ i, Within h i → Arm S (seed.Q i) q h
  lo : ∀ i (hi : Within h i), (row i hi).d.u = seed.Q (i-1)
  up : ∀ i (hi : Within h i), (row i hi).d.v = seed.Q (i+1)

variable {seed : Arm S q p (h+1)}
namespace Rows

theorem orient_all (hs : Spans S)
    (w : ∀ i, Within h i → Arm S (seed.Q i) q h) :
    ∃ D : Rows seed, ∀ i (hi : Within h i), (D.row i hi).d.partners =
      (w i hi).d.partners := by
  have he (i : ℤ) (hi : Within h i) := seed.aligned_at hs hi (w i hi)
  choose d l u e using he
  exact ⟨⟨d,l,u⟩,e⟩

variable (D : Rows seed)
def Q (i j : ℤ) := if hi : Within h i then (D.row i hi).Q j else q
def R (i j : ℤ) := if hi : Within h i then (D.row i hi).R j else p

theorem getQ {i : ℤ} (hi : Within h i) (j : ℤ) : D.Q i j = (D.row i hi).Q j := by
  rw [Q,dite_eq_left hi]

theorem getR {i : ℤ} (hi : Within h i) (j : ℤ) : D.R i j = (D.row i hi).R j := by
  rw [R,dite_eq_left hi]

theorem cell {i j : ℤ} (hi : Within h i) (hj : Within h j) :
    Regular S (seed.Q i) (D.Q i j) (D.R i j) := by
  rw [D.getQ hi,D.getR hi]
  exact (D.row i hi).reg hj

theorem edges {i j : ℤ} (hi : Within h i) (hj : Within h j) (hk : Within h (j+1)) :
    Regular S (seed.Q (i-1)) (D.Q i (j+1)) (D.R i j) ∧
    Regular S (seed.Q (i+1)) (D.Q i j) (D.R i (j+1)) ∧
    IsBase S (seed.Q i) (D.Q i (j+1)) (D.R i j) ∧
    IsBase S (seed.Q i) (D.Q i j) (D.R i (j+1)) := by
  simp only [D.getQ hi,D.getR hi]
  rw [← D.lo i hi,← D.up i hi]
  exact (D.row i hi).diagonal hj hk

theorem same_next {i : ℤ} (hi : Within h i) (hk : Within h (i+1)) :
    ∀ j, Within h j → D.Q i j = D.Q (i+1) j := by
  apply along_interval (fun j => D.Q i j = D.Q (i+1) j)
  · rw [D.getQ hi,D.getQ hk,(D.row i hi).pivot,(D.row (i+1) hk).pivot]
  intro j hj hj'
  have a := (D.edges hi hj hj').2.1
  have b := D.cell hk hj
  have c := (D.edges hk hj hj').1
  rw [add_sub_cancel_right] at c
  have d := D.cell hi hj'
  constructor
  · intro e
    rw [e] at a
    rw [a.unique b] at d
    exact d.swap_last.unique c.swap_last
  · intro e
    rw [e] at d
    rw [d.unique c] at a
    exact a.swap_last.unique b.swap_last

theorem same {i j : ℤ} (hi : Within h i) (hj : Within h j) : D.Q i j = D.Q 0 j := by
  apply along_interval (fun i => D.Q i j = D.Q 0 j) h rfl _ i hi
  intro k hk hk'
  rw [D.same_next hk hk' j hj]

theorem slide {i j : ℤ} (hi : Within h i) (hi' : Within h (i+1))
    (hj : Within h j) (hj' : Within h (j+1)) :
    D.R i (j+1) = D.R (i+1) j := by
  have a := (D.edges hi hj hj').2.1
  rw [D.same_next hi hi' j hj] at a
  exact a.unique (D.cell hi' hj)

theorem at_zero {i : ℤ} (hi : Within h i) : D.R i 0 = seed.R i := by
  have a := D.cell hi (j := 0) (by omega)
  rw [D.getQ hi,(D.row i hi).pivot] at a
  exact a.unique (seed.reg (i := i) (by unfold Within at *; omega)).swap

theorem sum_slot {i j : ℤ} (hi : Within h i) (hj : Within h j)
    (hk : Within h (i+j)) : D.R i j = seed.R (i+j) := by
  have aux (n : ℕ) : ∀ a b : ℤ, Within h a → Within h b → Within h (a+b) →
      b.natAbs ≤ n → D.R a b = seed.R (a+b) := by
    induction n with
    | zero =>
      intro a b ha _ _ hn
      rw [show b = 0 by omega,add_zero,D.at_zero ha]
    | succ n ih =>
      intro a b ha hb hab hn
      rcases lt_trichotomy b 0 with he|he|he
      · have ha' : Within h (a-1) := by unfold Within at *; omega
        have hb' : Within h (b+1) := by unfold Within at *; omega
        have e := D.slide ha' (by simpa using ha) hb hb'
        rw [sub_add_cancel] at e
        rw [← e,ih _ _ ha' hb' (by unfold Within at *; omega) (by omega)]
        congr 1
        omega
      · rw [he,add_zero,D.at_zero ha]
      · have ha' : Within h (a+1) := by unfold Within at *; omega
        have hb' : Within h (b-1) := by unfold Within at *; omega
        have e := D.slide ha ha' hb' (by simpa using hb)
        rw [sub_add_cancel] at e
        rw [e,ih _ _ ha' hb' (by unfold Within at *; omega) (by omega)]
        congr 1
        omega
  exact aux j.natAbs i j hi hj hk le_rfl

theorem hexagon {i j : ℤ} (hi : Within h i) (hj : Within h j)
    (hk : Within h (i+j)) : Regular S (seed.Q i) (D.Q 0 j) (seed.R (i+j)) := by
  have h := D.cell hi hj
  rwa [D.same hi hj,D.sum_slot hi hj hk] at h

end Rows

#print axioms along_interval
#print axioms Rows.orient_all
#print axioms Rows.getQ
#print axioms Rows.getR
#print axioms Rows.cell
#print axioms Rows.edges
#print axioms Rows.same_next
#print axioms Rows.same
#print axioms Rows.slide
#print axioms Rows.at_zero
#print axioms Rows.sum_slot
#print axioms Rows.hexagon
end
end OrchardAudit86.Weave
