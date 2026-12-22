import research.translation.ConicPairs
import research.translation.GapGeometry

/-! Quadratic dependence on the defect budget in the support theorem.
Trim partners and their mates at large defect degree, with no truncation
of the input set and no change to the meaning of exact triples. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Quantization
open OrchardTail (Pivot)
open OrchardLosses (total total_le total_const)
variable {S T X : Finset Point} {p : Point} {Q : Quad} {b : ℕ}

def heavy (S : Finset Point) (b : ℕ) := S.filter fun x => 48*b ≤ defectDegree S x

theorem heavy_bound (hb : 1 ≤ b) (hd : defects S ≤ b*S.card) :
    24 * (heavy S b).card ≤ S.card := by
  have h : ∑ _x ∈ heavy S b, 48*b ≤ ∑ x ∈ S, defectDegree S x := by
    apply le_trans _ (sum_le_sum_of_subset (f := defectDegree S) (show heavy S b ⊆ S from filter_subset _ _))
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  rw [sum_const,smul_eq_mul,sum_defectDegree] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*b by omega)
  nlinarith only [h,hd]

theorem long_heavy {l : Set Point} (hl : IsLine l) (hb : 1 ≤ b)
    (hc : 48*b < (pointsOn S l).card) : pointsOn S l ⊆ heavy S b := by
  intro x hx
  obtain ⟨hs,hxl⟩ := mem_pointsOn.mp hx
  refine mem_filter.mpr ⟨hs,?_⟩
  have hu : (pointsOn S l).erase x ⊆ defectNeighbors S x := by
    intro y hy
    obtain ⟨hne,hyl⟩ := mem_erase.mp hy
    obtain ⟨hys,hyl⟩ := mem_pointsOn.mp hyl
    rw [mem_defectNeighbors hs,mem_defectPairs]
    refine ⟨hs,hys,hne.symm,?_⟩
    change (pointsOn S (line x y)).card ≠ 3
    rw [← line_unique hl hxl hyl hne.symm]
    omega
  have := card_le_card hu
  rw [card_erase_of_mem hx] at this
  unfold defectDegree
  omega

def kept (S X : Finset Point) (p : Point) (b : ℕ) :=
  ((X.erase p) \ heavy S b) \ (X.filter (paired S (heavy S b) p))

theorem enough_kept (hb : 1 ≤ b) (hd : defects S ≤ b*S.card) (hp : p ∈ X)
    (hx : S.card ≤ 4*X.card) (hn : 24 ≤ S.card) :
    S.card ≤ 8*(kept S X p b).card := by
  have ha : (X.filter (paired S (heavy S b) p)).card ≤ (heavy S b).card :=
    mate_bound (S := S) p fun x hx => (mem_filter.mp hx).2
  have := heavy_bound hb hd
  have h₁ := card_le_card_sdiff_add_card (s := X.erase p) (t := heavy S b)
  have h₂ := card_le_card_sdiff_add_card (s := X.erase p \ heavy S b)
    (t := X.filter (paired S (heavy S b) p))
  rw [card_erase_of_mem hp] at h₁
  unfold kept
  omega

theorem kept_strip (h : StripPath S p T) (hb : 1 ≤ b)
    (hsize : 200*b < (kept S X p b ∩ T).card) :
    (∃ F, Supports p T F ∧ F.noLine) ∨
      ∃ P : Quad, P.LineFree ∧ ¬P.On p ∧ T ⊆ P.trace S := by
  let A := kept S X p b ∩ T
  have ht : A ⊆ T := inter_subset_right
  have light {x : Point} (hx : x ∈ A) : x ∉ heavy S b :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2
  have hline {l : Set Point} (hl : IsLine l) : (pointsOn A l).card ≤ 48*b := by
    by_cases hc : 48*b < (pointsOn S l).card
    · have he : pointsOn A l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨ha,hlx⟩ := mem_pointsOn.mp hx
        exact light ha (long_heavy hl hb hc (mem_pointsOn.mpr
          ⟨(mem_erase.mp (h.subset (ht ha))).2,hlx⟩))
      simp [he]
    apply le_trans _ (le_of_not_gt hc)
    apply card_le_card
    intro x hx
    obtain ⟨ha,hlx⟩ := mem_pointsOn.mp hx
    exact mem_pointsOn.mpr ⟨(mem_erase.mp (h.subset (ht ha))).2,hlx⟩
  change 200*b < A.card at hsize
  rcases h.classify with ⟨F,hF,hfree⟩ | ⟨l,m,hl,hm,hu⟩ | ⟨P,hP,hp,_,hs⟩ |
      ⟨_,_,_,l,hl,_,_,hit⟩
  · exact .inl ⟨F,hF,hfree⟩
  · have ha : A ⊆ pointsOn A l ∪ pointsOn A m := by
      intro x hx
      exact mem_union.mpr ((hu x (ht hx)).imp (fun hy => mem_pointsOn.mpr ⟨hx,hy⟩)
        (fun hy => mem_pointsOn.mpr ⟨hx,hy⟩))
    have := (card_le_card ha).trans (card_union_le _ _)
    have := hline hl
    have := hline hm
    omega
  · exact .inr ⟨P,hP,hp,hs⟩
  by_cases hc : 48*b < (pointsOn S l).card
  · have he : A ⊆ pointsOn A l := by
      intro x hx
      obtain ⟨y,hy,hr⟩ := h.pairs x (ht hx)
      refine mem_pointsOn.mpr ⟨hx,(hit x (ht hx) y hy hr).resolve_right fun hyl => ?_⟩
      obtain ⟨ha,hn⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact hn (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp ha).1).2,y,
        long_heavy hl hb hc (mem_pointsOn.mpr ⟨hr.r_mem,hyl⟩),hr⟩)
    have := (card_le_card he).trans (hline hl)
    omega
  have := h.pair_bound ht l (fun x hx => hit x (ht hx))
  omega

theorem large_strip (c : System S) (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card)
    (hj : total c.pivots Pivot.charge ≤ 90 * (defects S : ℤ))
    (hs : X ⊆ S) (hx : S.card ≤ 4*X.card) :
    ∃ p ∈ X, ∃ T ∈ c.strips p, 200*b < (kept S X p b ∩ T).card := by
  have hbb := Nat.le_mul_self b
  rw [mul_assoc] at hn
  have hj' : total c.pivots Pivot.charge ≤ 90 * (b : ℤ) * S.card := by
    have he : (defects S : ℤ) ≤ (b : ℤ)*S.card := by exact_mod_cast hd
    linarith only [he,hj]
  have havg : ∃ p ∈ X, (c.pivot p).charge ≤ 360*(b : ℤ) := by
    by_contra! hh
    have hu : ∑ _p ∈ X, 360*(b:ℤ) < ∑ p ∈ X, (c.pivot p).charge :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega)) hh
    rw [sum_const,nsmul_eq_mul] at hu
    have he := hu.trans_le ((c.subset_charge hs).trans hj')
    have hv := mul_le_mul_of_nonneg_left (show (S.card : ℤ) ≤ 4*X.card by omega)
      (Int.natCast_nonneg b)
    linarith only [he,hv]
  obtain ⟨p,hp,hh⟩ := havg
  refine ⟨p,hp,?_⟩
  by_contra! ht
  let A := kept S X p b
  have ha : A ⊆ S.erase p := by
    intro x h
    exact erase_subset_erase p hs (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hu := total_le (c.strips p)
    (f := fun T => ((A ∩ T).card : ℤ)) (g := fun _ => 200*(b : ℤ)) (by
      intro T hT
      exact_mod_cast ht T hT)
  rw [total_const] at hu
  have hq : S.card ≤ 8*A.card := enough_kept hb hd hp hx (by omega)
  have hcov := c.charge_subset (p := p) ha
  have := (c.pivot p).holes_nn
  have hnn := (c.pivot p).count_nn
  unfold Pivot.charge at hh
  rw [System.count] at hh hnn
  have hle := mul_le_mul_of_nonneg_right
    (show ((c.strips p).length : ℤ) ≤ 45*b by omega) (Int.natCast_nonneg b)
  have hn' : (10000000:ℤ)*((b:ℤ)*b) ≤ S.card := by exact_mod_cast hn
  have hq' : (S.card : ℤ) ≤ 8*A.card := by exact_mod_cast hq
  have hb' : (1:ℤ) ≤ b := by omega
  nlinarith only [hle,hu,hcov,hh,hnn,hn',hq',hb']

theorem small_conic (c : System S) (hc : c.Paths) (hb : 1 ≤ b)
    (hd : defects S ≤ b*S.card) (hn : 10000000*b*b ≤ S.card)
    (hj : total c.pivots Pivot.charge ≤ 90 * (defects S : ℤ)) (hq : Q.LineFree) :
    (Q.trace S).card ≤ 180*b := by
  by_cases hx : S.card ≤ 4*(Q.trace S).card
  · obtain ⟨p,hp,T,ht,ha⟩ := large_strip c hb hd hn hj (Q.trace_subset S) hx
    have path := hc p (Q.trace_subset S hp) T ht
    have hsub : kept S (Q.trace S) p b ∩ T ⊆ Q.trace S ∩ T := by
      apply inter_subset_inter _ (Subset.refl T)
      exact sdiff_subset.trans (sdiff_subset.trans (erase_subset _ _))
    have hu := ha.trans_le (card_le_card hsub)
    rcases kept_strip path hb ha with ⟨F,hF,hfree⟩|⟨P,hP,hno,hs⟩
    · have hv : (Q.trace S ∩ T).card ≤ 6 :=
        Quad.six hF.1 hfree hq.nonzero fun x he =>
          ⟨hF.2.2 x (mem_inter.mp he).2,(Quad.mem_trace.mp (mem_inter.mp he).1).2⟩
      omega
    have hv := hq.common_le_four hP ⟨p,fun he => hno (he.mpr (Quad.mem_trace.mp hp).2)⟩
      (A := Q.trace S ∩ T) fun _ he =>
        ⟨(Quad.mem_trace.mp (mem_inter.mp he).1).2,
         (Quad.mem_trace.mp (hs (mem_inter.mp he).2)).2⟩
    omega
  have hprod := (conic_product c hc hq).trans hj
  have hd' : (defects S : ℤ) ≤ (b:ℤ)*S.card := by exact_mod_cast hd
  by_contra! h
  have h₁ := mul_lt_mul_of_pos_right (show 180*(b:ℤ) < (Q.trace S).card by omega)
    (show (0:ℤ) < S.card by omega)
  have h₂ := mul_le_mul_of_nonneg_left
    (show (S.card : ℤ) ≤ 2*((S.card:ℤ)-2*(Q.trace S).card+1) by omega)
    (Int.natCast_nonneg (Q.trace S).card)
  linarith only [h₁,h₂,hprod,hd']


theorem arrangement_input (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card) :
    ∃ c : System S, c.Paths ∧ total c.pivots Pivot.charge ≤ 90 * (defects S : ℤ) := by
  rw [mul_assoc] at hn
  have := Nat.le_mul_self b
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
  obtain ⟨c,_,hj⟩ := Votes.real_budget hs hl
  exact ⟨c.system,c.paths,by omega⟩

theorem conic_bound (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card) (hq : Q.LineFree) :
    (Q.trace S).card ≤ 180*b := by
  obtain ⟨c,hc,hj⟩ := arrangement_input hb hd hn
  exact small_conic c hc hb hd hn hj hq

theorem quadratic_support (hb : 1 ≤ b) (hd : defects S ≤ b*S.card)
    (hn : 10000000*b*b ≤ S.card) :
    ∃ C : ProjectiveCubic.Curve, (S \ smoothSet S C.F).card ≤ 200*b := by
  obtain ⟨c,hc,hj⟩ := arrangement_input hb hd hn
  obtain ⟨p,hp,T,ht,ha⟩ := large_strip c hb hd hn hj (Subset.refl S) (by omega)
  have path := hc p hp T ht
  have hu := ha.trans_le (card_le_card (inter_subset_right
    (s₁ := kept S S p b) (s₂ := T)))
  obtain ⟨F,hf,hno⟩ : ∃ F, Supports p T F ∧ F.noLine := by
    rcases kept_strip path hb ha with h|⟨P,hP,_,hs⟩
    · exact h
    have := (card_le_card hs).trans (small_conic c hc hb hd hn hj hP)
    omega
  have hsize := hu.trans (hf.card_lt hp path.subset)
  have ho : (offSet S F).card < 200*b := by
    by_contra! h
    have hm := mul_nonneg (show (0:ℤ) ≤ (zeroSet S F).card-200*b by omega)
      (show (0:ℤ) ≤ (offSet S F).card-200*b by omega)
    have hz : ((zeroSet S F).card : ℤ) + (offSet S F).card = S.card := by
      exact_mod_cast zero_add_off S F
    have hd' : (defects S : ℤ) ≤ (b:ℤ)*S.card := by exact_mod_cast hd
    have hn' : (10000000:ℤ)*b*b ≤ S.card := by exact_mod_cast hn
    have hb' : (1:ℤ) ≤ b := by omega
    have hs : 10000000*(b:ℤ) ≤ S.card := by nlinarith only [hn',hb']
    have hv := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg b)
    have hw := congrArg (fun x : ℤ => (b:ℤ)*x) hz
    nlinarith only [hm,hw,hv,hb',hd',hj,c.exterior_product hf.1 hno]
  refine ⟨⟨F,hf.1,hno⟩,?_⟩
  change (S \ smoothSet S F).card ≤ 200*b
  rw [smooth_complement]
  have := singular_le_one (S := S) hno
  omega

#print axioms conic_bound
#print axioms quadratic_support

end Orchard.RealRows.Quantization
