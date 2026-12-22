import research.translation.QuantitativeStability

/-! The exact natural-power formulation of C and its unconditional tail.
No integer rounding of the recovered weight is used. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic Quantization
open Homogeneous (lift)
open OrchardTail (Pivot)
open OrchardLosses (total)

def budget (S : Finset Point) := max 1 ((defects S + S.card - 1) / S.card)

/-- The exact exponent 15001/10000, after raising both sides to 10000. -/
def InRange (S : Finset Point) := defects S ^ 10000 ≤ S.card ^ 15001

def Parent (H : Finset Homogeneous) : Prop :=
  ∃ (C : Curve) (o : Pt C) (B : Finset (Pt C)),
    letI := asGroup o (medial C)
    B.Nonempty ∧ CompletionClosed (star o o) B ∧ H = B.image Pt.rep

def Conclusion (S : Finset Point) : Prop :=
  ∃ H : Finset Homogeneous, Parent H ∧
    ((S.image lift \ H) ∪ (H \ S.image lift)).card ≤ 1254 * budget S

def Statement : Prop :=
  ∃ N : ℕ, ∀ S : Finset Point, N ≤ S.card → InRange S → Conclusion S

variable {S : Finset Point} {b : ℕ}

theorem ceiling (hn : 0 < S.card) (hb : 1 ≤ b) :
    budget S ≤ b ↔ defects S ≤ b * S.card := by
  rw [budget,max_le_iff,and_iff_right hb,Nat.div_le_iff_le_mul_add_pred hn,
    Nat.mul_comm S.card b]
  omega

theorem size (hn : 60000^3 ≤ S.card) (hr : InRange S) :
    30000 * budget S ≤ S.card := by
  have hn' : 0 < S.card := by omega
  have hd : defects S ^ 3 ≤ S.card ^ 5 := by
    apply (Nat.pow_le_pow_iff_left (show 10000 ≠ 0 by decide)).mp
    rw [← pow_mul,← pow_mul,show 3*10000 = 10000*3 by decide,pow_mul]
    exact (Nat.pow_le_pow_left hr 3).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hn' (by decide))
  have ht : 60000 * defects S ≤ S.card ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul hn hd).trans (by rw [← pow_succ'])
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 30000),ceiling hn' (by omega)]
  have hm := Nat.mul_le_mul_right S.card (show S.card ≤ 60000*(S.card/30000) by omega)
  by_contra! bad
  nlinarith only [ht,hm,bad]

def Large (S : Finset Point) :=
  ∃ C : Curve, S.card ≤ 2 * (zeroSet S C.F).card

structure Input (S : Finset Point) (c : ArrangementRuns S) : Prop where
  spans : Orchard.Dual.Spans S
  witnessed : c.Witnessed
  charge : total c.system.pivots Pivot.charge ≤ 90 * (defects S : ℤ)

theorem input (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 30000*b ≤ S.card) : ∃ c : ArrangementRuns S, Input S c := by
  have hs : Dual.Spans S := by
    apply Dual.spans_of_triple (by omega)
    have he := pair_equation S
    have := Nat.mul_le_mul_left S.card (show 2*b+1 ≤ S.card-1 by omega)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm S.card 2,
      Nat.mul_assoc,Nat.mul_comm S.card b] at this
    omega
  have hl : maxLine S + 6 < S.card := by
    unfold maxLine
    by_contra! h
    obtain ⟨l,hl,heq⟩ := exists_mem_eq_sup (lines S)
      (show (lines S).Nonempty by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at h
        change S.card ≤ 0+6 at h
        omega) (fun l => (pointsOn S l).card)
    rw [heq] at h
    have he := card_le_card (offDiag_subset_defect (S := S) (mem_lines.mp hl).1 (by omega))
    rw [offDiag_card,card_defectPairs] at he
    have h₁ := Nat.mul_le_mul_left (pointsOn S l).card
      (show 5*b+1 ≤ (pointsOn S l).card by omega)
    have h₂ := Nat.mul_le_mul_right b (show S.card ≤ 2*(pointsOn S l).card by omega)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm _ 5,Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc,Nat.mul_comm S.card b] at h₂
    have := Nat.le_mul_of_pos_right (pointsOn S l).card (show 0 < b by omega)
    omega
  obtain ⟨c,hw,hj⟩ := Votes.real_budget hs hl
  exact ⟨c,hs,hw,by omega⟩

private theorem missing_linear {G : Type*} [AddCommGroup G] {g : Point → G} {κ : G}
    {W : Finset Point} (hm : GroupModel W κ g) (hw : W ⊆ S)
    (hb : 1 ≤ b) (hn : 30000*b ≤ S.card)
    (hd : defects S ≤ b*S.card) (ho : (S \ W).card ≤ 204*b) :
    (missingPairs κ (W.image g)).card ≤ 210*b*(W.image g).card := by
  have row (p : Point) (hp : p ∈ W) :
      (missingRow κ (W.image g) (g p)).card ≤ 205*b + defectDegree S p := by
    have sub : missingRow κ (W.image g) (g p) ⊆ (Votes.miss S W p).image g := by
      intro y hy
      obtain ⟨hy,hout⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      rintro ⟨z,hz,hr⟩
      exact hout (mem_image.mpr ⟨z,hz,((hm.rule hp hx hz hr.pq hr.pr.symm hr.qr.symm).mp hr.col).symm⟩)
    have := (card_le_card sub).trans card_image_le
    have := Votes.miss_le hw hp
    omega
  rw [card_missingPairs_eq_sum,sum_image hm.inj,hm.card_labels]
  have hs := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hs
  have h := sum_le_sum_of_subset (f := defectDegree S) hw
  rw [sum_defectDegree] at h
  rw [card_sdiff_of_subset hw] at ho
  have hv := Nat.mul_le_mul_left b (show S.card ≤ 2*W.card by omega)
  nlinarith only [hs,h,hv,hd]


theorem recover {c : ArrangementRuns S} (hc : Input S c)
    (hn : 30000 * budget S ≤ S.card) (hl : Large S) : Conclusion S := by
  let b := budget S
  have hb : 1 ≤ b := le_max_left _ _
  change 30000*b ≤ S.card at hn
  have hd : defects S ≤ b*S.card := (ceiling (by omega) hb).mp le_rfl
  obtain ⟨C,hC⟩ := hl
  have hout : (offSet S C.F).card ≤ 203*b := by
    have hC' : (S.card : ℤ) ≤ 2 * (zeroSet S C.F).card := by exact_mod_cast hC
    have hd' : (defects S : ℤ) ≤ (b:ℤ)*S.card := by exact_mod_cast hd
    by_contra! bad
    have hm := mul_le_mul_of_nonneg_right hC' (Int.natCast_nonneg (offSet S C.F).card)
    have he := Nat.mul_lt_mul_of_pos_left bad (show 0 < S.card by omega)
    have he' : (S.card:ℤ)*(203*b) < (S.card:ℤ)*(offSet S C.F).card := by exact_mod_cast he
    nlinarith only [hm,he',hd',hc.charge,c.system.exterior_product C.full C.noLine,
      mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg S.card)]
  let W := smoothSet S C.F
  have ho : (S \ W).card ≤ 204*b := by
    unfold W
    rw [smooth_complement]
    have := singular_le_one (S := S) C.noLine
    omega
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  let _ := asGroup o (medial C)
  let A := W.image (label o)
  have hm : GroupModel W (star o o) (label o) := group_model o (medial C) S
  have hw : W ⊆ S := smoothSet_subset _ _
  have ht := card_sdiff_add_card_eq_card hw
  have ha : A.card = W.card := hm.card_labels
  obtain ⟨B,hcl,he,hr⟩ := recover_coset (k := 210*b) (A := A) (by omega)
    (by omega) (missing_linear hm hw hb hn hd ho)
  have hba := card_sdiff_add_card_inter A B
  have hne : B.Nonempty := by
    by_contra! h
    rw [h,sdiff_empty] at he
    omega
  let H := B.image Pt.rep
  refine ⟨H,⟨C,o,B,hne,hcl,rfl⟩,?_⟩
  have hh : (A ∩ B).card ≤ (S.image lift ∩ H).card := by
    apply card_le_card_of_injOn Pt.rep
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_inter.mp hp
      refine mem_inter.mpr ⟨?_,mem_image_of_mem _ hp'⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [label_rep o hq]
      exact mem_image_of_mem _ (hw hq)
    exact fun _ _ _ _ e => Pt.ext e
  have ha' := card_image_le (s := S) (f := lift)
  have hb' : H.card ≤ B.card := card_image_le
  have hs := card_sdiff_add_card_inter (S.image lift) H
  have ht' := card_sdiff_add_card_inter H (S.image lift)
  rw [inter_comm H] at ht'
  have hu := card_sdiff_add_card_inter B A
  rw [inter_comm B] at hu
  apply (card_union_le _ _).trans
  change _ ≤ 1254*b
  omega

#print axioms size
#print axioms input
#print axioms recover
end Orchard.RealRows.TheoremC
