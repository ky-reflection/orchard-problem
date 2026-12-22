import research.translation.CrossVotes

/-!
From a real arrangement charge to votes for one permutation.
The hypotheses do not include a curve, group labelling or a candidate seed.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Votes
open OrchardPlane (Form)
open Orchard.Dual (Spans)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {p : Point} {d : Run} {k t M : ℕ}

-- Use the actual geometric budget even for non-violations.
theorem real_budget (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    ∃ c : ArrangementRuns S, c.Witnessed ∧ total c.system.pivots Pivot.charge +
      288 + 90 * ((highPoints S).card : ℤ) + 22 * (richCost S : ℤ) ≤ 90 * (defects S : ℤ) := by
  open Orchard.Dual in
    obtain ⟨c,hw,hc⟩ := regular_credit hs hn
    have := rim_joint hs (by omega)
    have := free_multiple hs
    have := high_excess S
    have := mass_split S
    have := mass_le S
    have := highPoints_bound S
    have := wide_bound hs
    unfold defects at *
    exact ⟨c,hw,by omega⟩

theorem cap (k : ℕ) : (price k).cap = k := by simp [price,Quote.cap]

-- Clipping makes the cost of a run bounded independently of its length.
theorem own (hk : k = 2*t+3) (m : ℕ) (hm : 5 ≤ m) :
    2*m*k ≤ (2*m-8)*(price k).score m + 8*k + 2*t*t := by
  change 2*m*k ≤ (2*m-8)*(min (k+1) m - 1) + 8*k + 2*t*t
  have ha : 2*m-8+8 = 2*m := by omega
  by_cases he : k+1 ≤ m
  · rw [min_eq_left he,Nat.add_sub_cancel,← add_mul,ha]
    omega
  rw [min_eq_right (by omega)]
  have hb : m-1+1 = m := by omega
  nlinarith [congrArg (fun z : ℕ => z * (m-1)) ha, congrArg (fun z : ℕ => z*m) hb,
    Nat.mul_self_le_mul_self (show 4 ≤ m by omega), sq_nonneg ((m:ℤ) - t - 4)]

theorem reverse (c : ArrangementRuns S) (k : ℕ) (h : d.Valid S p) (ht : d.Traced S p) :
    (∑ x ∈ d.partners, (price k).score (c.height x p)) ≤
    (∑ x ∈ d.partners, (price k).score (c.reciprocal p d x)) + 4*k := by
  let f (x : Point) := (price k).score (c.reciprocal p d x) + k - (price k).score (c.height x p)
  have he (x : Point) :
      f x + (price k).score (c.height x p) = (price k).score (c.reciprocal p d x) + k := by
    have := ((price k).small (c.height x p)).trans_eq (cap k)
    unfold f
    omega
  have hx (x : Point) (hi : d.Inside S p x) : k ≤ f x := by
    unfold f ArrangementRuns.reciprocal
    rw [ite_eq_left hi]
    omega
  have hm := h.five
  have hb := h.trimmed f (t := 1) (r := k) (by omega) (fun i hi =>
    ⟨hx _ (Run.inside_pair h ht hi).1,hx _ (Run.inside_pair h ht hi).2⟩)
  simp only [mul_one] at hb
  have hh := sum_congr (s₁ := d.partners) rfl (fun x _ => he x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,h.card] at hh
  have he' : (2*d.m-4)*k+4*k=2*d.m*k := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  omega

def Limit (k t M : ℕ) := 12*k + 2*t*t + M

def Sparse (c : ArrangementRuns S) (k M : ℕ) :=
  ∀ p ∈ S, ∀ d ∈ c.runs p, ∀ F : Form ℝ, Supports p d.partners F → F.noLine →
    (∑ x ∈ d.partners, (price k).score (c.reciprocal p d x)) ≤ M

-- A rich line can affect at most two partners per point of that line.
def affected (S : Finset Point) (p : Point) (l : Set Point) :=
  pointsOn S l ∪ S.filter fun x => ∃ y ∈ pointsOn S l, Regular S p x y

def refund (S : Finset Point) (p x : Point) : ℕ :=
  ∑ l ∈ (lines S).filter (fun l => 5 ≤ (pointsOn S l).card),
    if x ∈ affected S p l then 2*((pointsOn S l).card-1) else 0

theorem refund_bound (S : Finset Point) (p : Point) :
    ∑ x ∈ S, refund S p x ≤ 8*richCost S := by
  unfold refund richCost
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro l _
  have h := mate_bound (S := S) (A := S.filter fun x => ∃ y ∈ pointsOn S l, Regular S p x y)
    (B := pointsOn S l) p (fun x hx => (mem_filter.mp hx).2)
  have hb : (S.filter fun x => x ∈ affected S p l).card ≤ 2*(pointsOn S l).card := by
    have hs : S.filter (fun x => x ∈ affected S p l) ⊆ affected S p l :=
      fun _ hx => (mem_filter.mp hx).2
    have hu := (card_le_card hs).trans (card_union_le _ _)
    omega
  rw [← sum_filter,sum_const,smul_eq_mul]
  have := Nat.mul_le_mul_right (2*((pointsOn S l).card-1)) hb
  nlinarith [twice_choose_two (pointsOn S l).card]

private theorem rich_hit (h : d.Valid S p) (hh : p ∉ highPoints S)
    (hn : ¬∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine) :
    ∃ l, IsLine l ∧ d.m ≤ (pointsOn S l).card ∧
      ∀ x ∈ d.partners, ∀ y ∈ d.partners, Regular S p x y → x ∈ l ∨ y ∈ l := by
  have hh' := h.path
  suffices ∃ l, IsLine l ∧ ∀ x ∈ d.partners, ∀ y ∈ d.partners, Regular S p x y →
      x ∈ l ∨ y ∈ l by
    obtain ⟨l,hl,hit⟩ := this
    have hb := hh'.pair_bound (Subset.refl d.partners) l hit
    rw [h.card] at hb
    exact ⟨l,hl,by omega,hit⟩
  rcases hh'.classify with ⟨F,hf,hl⟩|ht|⟨_,_,_,he,_⟩|⟨_,_,_,l,hl,_,_,hit⟩
  · exact (hn ⟨F,hf,hl⟩).elim
  · obtain ⟨l,m,hl,hm,hu⟩ := ht
    by_cases h₁ : 4 ≤ (pointsOn S l).card
    · refine ⟨m,hm,?_⟩
      intro x hx y hy hxy
      by_cases e : x ∈ m
      · exact Or.inl e
      exact Or.inr ((hu y hy).resolve_left
        (hxy.swap.swap_last.avoids hl h₁ ((hu x hx).resolve_right e)))
    have h₂ : 4 ≤ (pointsOn S m).card := by
      have hs : d.partners ⊆ pointsOn S l ∪ pointsOn S m := by
        intro x hx
        have hx' := (mem_erase.mp (hh'.subset hx)).2
        exact mem_union.mpr ((hu x hx).imp (fun a => mem_pointsOn.mpr ⟨hx',a⟩)
          (fun a => mem_pointsOn.mpr ⟨hx',a⟩))
      have := (card_le_card hs).trans (card_union_le _ _)
      have := hh'.size
      omega
    refine ⟨l,hl,?_⟩
    intro x hx y hy hxy
    by_cases e : x ∈ l
    · exact Or.inl e
    exact Or.inr ((hu y hy).resolve_right
      (hxy.swap.swap_last.avoids hm h₂ ((hu x hx).resolve_left e)))
  · exact (hh he).elim
  · exact ⟨l,hl,hit⟩

theorem rich_refund (h : d.Valid S p) (hh : p ∉ highPoints S)
    (hn : ¬∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine)
    {x : Point} (hx : x ∈ d.partners) : 2*(d.m-1) ≤ refund S p x := by
  obtain ⟨l,hl,he,hit⟩ := rich_hit h hh hn
  have hf := h.five
  obtain ⟨y,hy,g⟩ := h.pairs x hx
  have ha : x ∈ affected S p l := by
    rcases hit x hx y hy g with e | e
    · exact mem_union_left _ (mem_pointsOn.mpr ⟨g.q_mem,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g.q_mem,y,mem_pointsOn.mpr ⟨g.r_mem,e⟩,g⟩)
  have hm : l ∈ (lines S).filter (fun l => 5 ≤ (pointsOn S l).card) :=
    mem_filter.mpr ⟨mem_lines.mpr ⟨hl,by omega⟩,by omega⟩
  unfold refund
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hm)
  rw [ite_eq_left ha]
  omega

def net (c : ArrangementRuns S) (k : ℕ) (p x : Point) :=
  c.entry (price k) p x - refund S p x

theorem run_bound (c : ArrangementRuns S) (hw : c.Witnessed)
    (hk : k = 2*t+3) (hl : (k+1)^2 ≤ Limit k t M) (hsp : Sparse c k M)
    (hp : p ∈ S) (hd : d ∈ c.runs p) :
    (∑ x ∈ d.partners, net c k p x) ≤ Limit k t M := by
  have h := c.valid p hp d hd
  have ht := (hw p hp d hd).2
  have hlow := c.own_score (price k) h ht hd
  have ho := own hk _ h.five
  have hle : (∑ x ∈ d.partners, net c k p x) ≤ ∑ x ∈ d.partners, c.entry (price k) p x :=
    sum_le_sum (fun _ _ => Nat.sub_le _ _)
  by_cases hh : p ∈ highPoints S
  · apply hle.trans
    apply c.entry_high_basic {price k with allowance := Limit k t M} hh _ h ht hd
    intro m hm
    change 2*m*(price k).cap ≤ Limit k t M + (2*m-8)*(price k).score m
    rw [cap]
    unfold Limit
    have := own hk m hm
    omega
  by_cases hF : ∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine
  · obtain ⟨F,hf,hfree⟩ := hF
    have he := c.entry_clean_basic (price k) hh (cap k).le h
    change _ + _ = 2*d.m*k + _ at he
    have := reverse c k h ht
    have := hsp p hp d hd F hf hfree
    unfold Limit
    omega
  have hu : ∀ x ∈ d.partners, net c k p x ≤ 2*k-2*(d.m-1) := by
    intro x hx
    have h₁ := c.entry_le (price k) p x
    rw [cap] at h₁
    change _ ≤ k+k at h₁
    have := rich_refund h hh hF hx
    unfold net
    omega
  have hb := sum_le_sum hu
  rw [sum_const,smul_eq_mul,h.card] at hb
  apply hb.trans
  apply le_trans _ hl
  by_cases hc : 2*k ≤ 2*(d.m-1)
  · rw [Nat.sub_eq_zero_of_le hc,mul_zero]; exact Nat.zero_le _
  have he : 2*k-2*(d.m-1)+2*d.m=2*k+2 := by have := h.five; omega
  nlinarith [congrArg (fun z : ℕ => d.m * z) he, sq_nonneg (2*(d.m:ℤ)-k-1)]

theorem sparse_bound (c : ArrangementRuns S) (hw : c.Witnessed)
    (hk : k = 2*t+3) (hl : (k+1)^2 ≤ Limit k t M) (hlim : 16*k ≤ Limit k t M)
    (hsp : Sparse c k M) :
    8 * (((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ)-1)*k)) +
      ((Limit k t M:ℤ) - 16*k) * (2*(defects S:ℤ)) ≤
      Limit k t M * total c.system.pivots Pivot.charge + 64*(S.card:ℤ)*richCost S := by
  have hcost := ordered_cost S (fun p x => c.entry (price k) p x)
    (fun p x => (price k).score (c.height p x)) (k:ℤ) (by
      intro p hp x hx
      unfold ArrangementRuns.entry
      change (if p ∈ highPoints S then (0:ℤ) else k) + _ - _ ≤
        ((if p ∈ highPoints S then 0 else k) + _ - _ : ℕ)
      split_ifs <;> omega)
  have hpivot (p : Point) (hp : p ∈ S) :
      8 * (∑ x ∈ S.erase p, (c.entry (price k) p x : ℤ)) +
      ((Limit k t M:ℤ) - 16*k) * (defectDegree S p:ℤ) ≤
      (Limit k t M:ℤ) * (c.system.pivot p).charge + 64*(richCost S:ℤ) := by
    let U := System.union ((c.runs p).map Run.partners)
    have hsub : U ⊆ S := by
      intro x hx
      obtain ⟨d,hd,hx'⟩ := System.exists_strip (L := (c.runs p).map Run.partners) hx
      exact (mem_erase.mp ((c.path hp hd).subset hx')).2
    have hu := run_sum_bound (c.runs p) (net c k p) (Limit k t M)
      (fun d hd => run_bound c hw hk hl hsp hp hd)
    have hsum : (∑ x ∈ U, c.entry (price k) p x) ≤
        (c.runs p).length * Limit k t M + 8*richCost S := by
      apply le_trans _ (Nat.add_le_add hu ((sum_le_sum_of_subset (f := refund S p) hsub).trans
        (refund_bound S p)))
      rw [← sum_add_distrib]
      exact sum_le_sum (fun x _ => by unfold net; omega)
    let a : Quote := {price k with allowance := Limit k t M}
    have ha : 8*(a.price+a.cap) ≤ a.allowance := by
      change 8*(k+(price k).cap) ≤ Limit k t M
      rw [cap]
      omega
    have hh := c.account_with (a := a) ha hp (8*richCost S) hsum
    change 8 * (∑ q ∈ S.erase p, (c.entry (price k) p q : ℤ)) +
      ((Limit k t M:ℤ) - 8*((k:ℤ)+(price k).cap)) * (defectDegree S p:ℤ) ≤
      (Limit k t M:ℤ) * (c.system.pivot p).charge + 8*((8*richCost S:ℕ):ℤ) at hh
    rw [cap] at hh
    push_cast at hh
    linarith only [hh]
  have h := sum_le_sum hpivot
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,sum_defectDegree,
    Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,← mul_sum,← System.total_charge,
    sum_const,nsmul_eq_mul] at h
  linarith only [h,hcost]


def Gap (S : Finset Point) (k t M : ℕ) : Prop :=
  (Limit k t M : ℤ) * (88*(defects S:ℤ) - 288 - 90*(highPoints S).card - 22*(richCost S:ℤ)) +
    64*(S.card:ℤ)*richCost S <
    8*k*(((S.card:ℤ) - (highPoints S).card)*((S.card:ℤ)-1) - 4*(defects S:ℤ))

def Witness (S : Finset Point) (k M : ℕ) : Prop :=
  ∃ p ∈ S, ∃ (d : Run) (F : Form ℝ) (T : Equiv.Perm Point),
    d.Valid S p ∧ Supports p d.partners F ∧ F.noLine ∧
    (∀ x ∈ S, T x ∈ S) ∧ T p = d.u ∧ T p ≠ p ∧
    (∀ i, i+1 < d.m → T (d.q (i+1)) = d.q i ∧ T (d.r i) = d.r (i+1)) ∧
    Unanimous S (smoothSet S F) p T ∧
    M < 2*d.m*k ∧
    2*(M+1) ≤ mass S (smoothSet S F) d.partners T p k

theorem not_sparse (hs : Spans S) (hn : maxLine S + 6 < S.card)
    (hk : k = 2*t+3) (hl : (k+1)^2 ≤ Limit k t M)
    (hlim : 16*k ≤ Limit k t M) (hgap : Gap S k t M) :
    ∃ c : ArrangementRuns S, ¬Sparse c k M := by
  obtain ⟨c,hw,hc⟩ := real_budget hs hn
  have hmany : ¬Sparse c k M := by
    intro h
    have h₁ := sparse_bound c hw hk hl hlim h
    have h₂ := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg (Limit k t M))
    unfold Gap at hgap
    linarith only [h₁,h₂,hgap]
  exact ⟨c,hmany⟩

theorem vote_existence (hs : Spans S) (hn : maxLine S + 6 < S.card)
    (hk : k = 2*t+3) (hl : (k+1)^2 ≤ Limit k t M)
    (hlim : 16*k ≤ Limit k t M) (hgap : Gap S k t M) :
    Witness S k M := by
  obtain ⟨c,hmany⟩ := not_sparse hs hn hk hl hlim hgap
  unfold Sparse at hmany
  push Not at hmany
  obtain ⟨p,hp,d,hd,F,hf,hl',hm⟩ := hmany
  have hv := c.valid p hp d hd
  obtain ⟨T,hT,hu,hne,hstrings,hun,hmass⟩ := agreement c hs hv hf hl'
  refine ⟨p,hp,d,F,T,hv,hf,hl',hT,hu,hne,hstrings,hun,?_,by have := hmass k; omega⟩
  have hh := sum_le_sum (s := d.partners) fun x _ => ((price k).small (c.reciprocal p d x)).trans_eq (cap k)
  rw [sum_const,smul_eq_mul,hv.card] at hh
  exact lt_of_lt_of_le hm hh

#print axioms vote_existence

theorem initial (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    Spans S ∧ maxLine S + 6 < S.card := by
  constructor
  · apply Orchard.Dual.spans_of_triple (by omega)
    have h := pair_equation S
    have := Nat.mul_le_mul_left S.card (show 3 ≤ S.card-1 by omega)
    omega
  by_contra! he
  obtain ⟨l,hl,heq⟩ : ∃ l ∈ lines S, maxLine S = (pointsOn S l).card := by
    unfold maxLine
    have hne : (lines S).Nonempty := by
      by_contra h
      rw [maxLine,not_nonempty_iff_eq_empty.mp h,sup_empty] at he
      change S.card ≤ 0+6 at he
      omega
    exact exists_mem_eq_sup _ hne _
  rw [heq] at he
  have h := card_le_card (offDiag_subset_defect (S := S) (mem_lines.mp hl).1 (by omega))
  rw [offDiag_card,card_defectPairs] at h
  have hu := Nat.mul_le_mul_left (pointsOn S l).card (show 4 ≤ (pointsOn S l).card by omega)
  omega

theorem force_gap (hd : defects S ≤ S.card) (hp : 0 < Limit k t M)
    (hh : 8*k*(S.card-1) ≤ 90*Limit k t M)
    (hr : 64*S.card ≤ 22*Limit k t M)
    (hb : 11*Limit k t M ≤ k*(S.card-5)) (hn : 500 ≤ S.card) : Gap S k t M := by
  have hh' : 8*(k:ℤ)*(S.card-1:ℤ) ≤ 90*Limit k t M := by
    rw [mul_sub,mul_one, sub_le_iff_le_add]
    exact_mod_cast (show 8*k*S.card ≤ 90*Limit k t M + 8*k by
      have he := congrArg (fun z : ℕ => 8*k*z) (Nat.sub_add_cancel (show 1 ≤ S.card by omega))
      nlinarith)
  have hb' : 11*(Limit k t M:ℤ) ≤ k*((S.card:ℤ)-5) := by
    have he := congrArg (fun z : ℕ => k*z) (Nat.sub_add_cancel (show 5 ≤ S.card by omega))
    have h : 11*Limit k t M + k*5 ≤ k*S.card := by nlinarith
    rw [mul_sub, le_sub_iff_add_le]
    exact_mod_cast h
  have hr' : 64*(S.card:ℤ) ≤ 22*Limit k t M := by exact_mod_cast hr
  have hd' : (defects S:ℤ) ≤ S.card := by exact_mod_cast hd
  have hp' : 0 < (Limit k t M : ℤ) := by exact_mod_cast hp
  unfold Gap
  linarith only [hp',mul_le_mul_of_nonneg_right hh' (Int.natCast_nonneg (highPoints S).card),
    mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg (richCost S)),
    mul_le_mul_of_nonneg_right hb' (Int.natCast_nonneg S.card),
    mul_le_mul_of_nonneg_left hd' (Int.natCast_nonneg (Limit k t M)),
    mul_le_mul_of_nonneg_left hd' (Int.natCast_nonneg k)]

-- A single symbolic choice of parameters, valid for all n >= 500.
theorem parameters {n : ℕ} (hn : 500 ≤ n) (ht : t = n/32) (hk : k = 2*t+3) :
    ∃ M, (k+1)^2 ≤ Limit k t M ∧ 16*k ≤ Limit k t M ∧
      8*k*(n-1) ≤ 90*Limit k t M ∧ 64*n ≤ 22*Limit k t M ∧
      11*Limit k t M ≤ k*(n-5) ∧ k*n ≤ 28*M := by
  let C := k*(n-5)/11
  have hk' : 33 ≤ k := by omega
  have he := congrArg (fun z : ℕ => k*z) (Nat.sub_add_cancel (show 5 ≤ n by omega))
  have ha : k*n ≤ 11*C+6*k := by
    unfold C
    change k*(n-5+5)=k*n at he
    rw [Nat.mul_add] at he
    omega
  have hc : 11*C ≤ k*(n-5) := by unfold C; omega
  have h₁ : (k+1)^2 ≤ C := by
    have := Nat.mul_le_mul_left k (show 11*k+29 ≤ n by omega)
    nlinarith
  have h₂ : 16*k ≤ C := by nlinarith
  have h₃ : 8*k*(n-1) ≤ 90*C := by
    have := Nat.mul_le_mul_left k hn
    nlinarith [Nat.mul_le_mul_left k (Nat.sub_le n 1)]
  have h₄ : 64*n ≤ 22*C := by
    nlinarith [Nat.mul_le_mul_right (n-6) hk',
      congrArg (fun z : ℕ => k*z) (Nat.sub_add_cancel (show 6 ≤ n by omega)),
      Nat.sub_add_cancel (show 6 ≤ n by omega)]
  have h₅ : 28*(12*k+2*t*t) + k*n ≤ 28*C := by
    have ht' : 32*t ≤ n := by omega
    have hsq : 2*t*t + k ≤ k*t := by nlinarith
    nlinarith [Nat.mul_le_mul_left k hn, Nat.mul_le_mul_left k ht']
  refine ⟨C-(12*k+2*t*t),?_⟩
  rw [show Limit k t (C-(12*k+2*t*t)) = C from Nat.add_sub_of_le (by omega)]
  exact ⟨h₁,h₂,h₃,h₄,hc,by omega⟩

theorem linear_defect (hn : 500 ≤ S.card) (hd : defects S ≤ S.card) :
    ∃ k M, k = 2*(S.card/32)+3 ∧ k*S.card ≤ 28*M ∧ Witness S k M := by
  let k := 2*(S.card/32)+3
  obtain ⟨M,h₁,h₂,h₃,h₄,h₅,h₆⟩ := parameters hn rfl (show k = _ from rfl)
  obtain ⟨hs,hl⟩ := initial hn hd
  exact ⟨k,M,rfl,h₆,vote_existence hs hl (t := S.card/32) rfl h₁ h₂
    (force_gap hd (by unfold k at *; omega) h₃ h₄ h₅ hn)⟩

theorem five_hundred (hn : S.card = 500) (hd : defects S ≤ 496) :
    Witness S 35 666 := by
  obtain ⟨hs,hl⟩ := initial (show 500 ≤ S.card by omega) (by omega)
  apply vote_existence hs hl (t := 16) (by decide) (by decide) (by decide)
  unfold Gap Limit
  rw [hn]
  push_cast
  omega

#print axioms linear_defect
#print axioms five_hundred

end Orchard.RealRows.Votes
