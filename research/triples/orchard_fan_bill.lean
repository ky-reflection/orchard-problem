import triples.orchard_fan_pack
import triples.orchard_fan_scan
import triples.orchard_deep_cut
import triples.orchard_reserve

namespace OrchardFan
open OrchardIncidence (Family Removal Bill cons_sum sum_scale)
open OrchardLosses (total total_le total_perm total_add total_const)
open OrchardRange (need pay)
open OrchardDeepCut (f target)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

/-- All three unit charges, as well as the total revenue, are in
    sixteenths. The unit price is p/4. -/
def ordinaryCharge (p : Int) : Int :=
  if p ≤ 48 then 120-7*p else if p ≤ 72 then 216-9*p else 72-7*p
def faceCharge (p : Int) : Int :=
  if p ≤ 48 then 192+4*p else 48+7*p
def highCharge (p : Int) : Int := 10*p+48
def combined (p : Int) : Int := ordinaryCharge p+4*faceCharge p
def revenue (n p : Int) : Int :=
  16*n*(n-1)-(32+combined p)*f n+12*faceCharge p

def enough (b : Block) : Bool :=
  (OrchardDeepCut.numbers b.first b.last).all (fun n =>
    b.rows.all (fun s => decide (s.need ≤ revenue n s.price)))

theorem reserves : blocks.all enough = true := by decide +kernel

theorem enough_for {n : Int} {b : Block} {s : Slice} (hb : b ∈ blocks)
    (hn : inRange n b = true) (hs : s ∈ b.rows) : s.need ≤ revenue n s.price := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hn
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp reserves b hb) n (OrchardDeepCut.belongs hl hu)) s hs)

/-- t is the number of exact triples, x the ordinary vertices, a the
    total high pair cost, b the total high Euler correction, y the high
    rays and q the failed corners off the high vertices. The signed
    contributions are I from integral curves and R from the other pieces. -/
def Local (n p I : Int) : Prop :=
  ∃ e t x a b y q R : Int, e ≤ f n ∧ e=x+a ∧ 6*t=n*(n-1)-2*e ∧
    q ≤ 4*(x-3-b) ∧
    96*t ≤ I+R+ordinaryCharge p*x+faceCharge p*q+highCharge p*y ∧
    R+highCharge p*y ≤ combined p*a+4*faceCharge p*b

theorem star {n p I : Int} (hp : 44 ≤ p) (hq : p ≤ 96)
    (h : Local n p I) : revenue n p ≤ I := by
  obtain ⟨e,t,x,a,b,y,q,R,he,ha,ht,hg,hi,hr⟩ := h
  have hf : 0 ≤ faceCharge p := by unfold faceCharge; split <;> omega
  have hc : 0 ≤ 32+combined p := by
    unfold combined ordinaryCharge faceCharge
    split
    · omega
    split <;> omega
  have h₁ := Int.mul_le_mul_of_nonneg_left he hc
  have h₂ := Int.mul_le_mul_of_nonneg_left hg hf
  have heq : I-revenue n p =
      (I+R+ordinaryCharge p*x+faceCharge p*q+highCharge p*y-96*t)
      +(combined p*a+4*faceCharge p*b-(R+highCharge p*y))
      +(faceCharge p*(4*(x-3-b))-faceCharge p*q)
      +((32+combined p)*f n-(32+combined p)*e) := by
    unfold revenue combined
    grind
  omega

def pure (a : Int) := if 17 ≤ a then a*(a-3)+6 else a*(a-1)
def cutBase (n m : Int) := n*(n-1)+f n-3*m*(n-m)
def allowed (n m : Int) := min (pure m) (cutBase n m - target n m)

/-- Only the removed row needs a loss bound. -/
def Cut (n m L : Int) : Prop :=
  ∃ W : Int, 0 ≤ W ∧ L ≤ cutBase n m-W ∧
    (120 ≤ n → n ≤ 150 → 3*(n-m) ≤ m → m < 4*(n-m)+14 →
      OrchardDeepCut.Input n m (n-m) W)

theorem afterCut {n m L : Int} (hL : L ≤ pure m) (h : Cut n m L) :
    L ≤ allowed n m := by
  obtain ⟨W,hw,hb,hi⟩ := h
  have := OrchardDeepCut.bound_or_zero (n:=n) (m:=m) (k:=n-m) (by omega) hw hi
  unfold allowed
  omega

theorem two {n : Int} (F : Family n) (i j : F.α) (hi : i ∈ F.C) (hj : j ∈ F.C)
    (hne : i ≠ j) : F.a i + F.a j ≤ n+9 := by
  have h := total_le F.P (f:=fun p => F.m i p + F.m j p)
      (g:=fun p => 1 + F.m i p * F.m j p) (by
    intro p hp
    rcases F.matrix.binary i hi p hp with h|h <;>
      rcases F.matrix.binary j hj p hp with h'|h' <;> rw [h,h'] <;> decide)
  rw [total_add,total_add,F.matrix.size i hi,F.matrix.size j hj,total_const,Int.mul_one] at h
  have := F.matrix.inter i hi j hj hne
  have := F.size
  omega

variable {n m : Int} {F : Family n}

/-- One family and the same pieces at every price. For the primary
    batch use the full loss input, including its translation alternatives. -/
structure Inventory (F : Family n) (m : Int)
    (stock : F.α → List Batch) (L : F.α → Int) : Prop where
  size : ∀ i ∈ F.C, F.a i ≤ m
  pureLines : ∀ i ∈ F.C, L i ≤ pure (F.a i)
  legal : ∀ i ∈ F.C, ∀ b ∈ stock i, Legal b (L i)
  counts : ∀ p : Int, 44 ≤ p → p ≤ 96 →
    Local n p (total F.C (fun i => income (stock i) p))

def Quotes (F : Family n) (stock : F.α → List Batch) (L : F.α → Int)
    (m : Int) (b : Block) (s : Slice) : Prop :=
  ∃ (R : List F.α) (z : F.α → Int × Int),
    ((b.low=0 ∧ F.C.Perm R) ∨
      (b.low≠0 ∧ ∃ i, F.C.Perm (i::R) ∧ F.a i=m ∧ Cut n m (L i) ∧
        Limit (stock i) (allowed n m) s.price (revenue n s.price-s.need))) ∧
    ∀ i ∈ R, (z i).1=F.a i ∧ ((z i).2=0 ∨ z i ∈ s.rates) ∧
      Limit (stock i) (pure (F.a i)) s.price (z i).2

def Input (n : Int) : Prop :=
  ∃ (m : Int) (F : Family n) (stock : F.α → List Batch) (L : F.α → Int),
    0 ≤ m ∧ m < 4*(n-m)+14 ∧ Inventory F m stock L ∧
    ∀ b ∈ blocks, inRange n b = true → handles n m b = true →
      ∀ s ∈ b.rows, Quotes F stock L m b s


variable {stock : F.α → List Batch} {L : F.α → Int} {b : Block} {s : Slice}

theorem demand (b : Block) (s : Slice) : need (band b s) b.last = 250000*s.need := by
  simp only [need,band]
  omega

private theorem keep {α : Type} (R : List α) (p : α → Int) :
    total R p ≤ total (R.filter (fun i => decide (0 < p i))) p := by
  induction R with
  | nil => simp
  | cons i L ih =>
    rw [List.filter_cons,cons_sum]
    split
    · rw [cons_sum]; omega
    · rename_i h
      simp only [decide_eq_true_eq] at h
      omega

/-- The incidence step does not depend on a particular local price table.
    If a primary is removed, only its remaining total is used. -/
def Prices (F : Family n) (m : Int) (amount : F.α → Int) (b : Block) (s : Slice) : Prop :=
  ∃ (R : List F.α) (z : F.α → Int × Int),
    ((b.low=0 ∧ F.C.Perm R) ∨
      (b.low≠0 ∧ ∃ i, F.C.Perm (i::R) ∧ F.a i=m)) ∧
    s.need ≤ total R amount ∧
    ∀ i ∈ R, (z i).1=F.a i ∧ ((z i).2=0 ∨ z i ∈ s.rates) ∧ amount i ≤ (z i).2

theorem assemble {amount : F.α → Int}
    (hsize : ∀ i ∈ F.C, F.a i ≤ m)
    (hm : handles n m b = true)
    (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hq : Prices F m amount b s) :
    Bill F.C F.a (profiles s) b.last (band b s) := by
  obtain ⟨hl,_,ht⟩ := of_decide_eq_true hm
  obtain ⟨R,z,hr,hdebit,hz⟩ := hq
  have ha : Removal F.C R F.a b.last (band b s) ∧
      (∀ i ∈ R, i ∈ F.C ∧ F.a i ≤ b.top) := by
    unfold top at ht
    rcases hr with ⟨h,hp⟩|⟨h,i,hp,hi⟩
    · rw [ite_eq_left h] at ht
      refine ⟨Or.inl ⟨h,hp⟩,?_⟩
      intro j hj
      have h' := hp.mem_iff.mpr hj
      exact ⟨h',Int.le_trans (hsize j h') ht⟩
    · rw [ite_eq_right h] at ht
      obtain ⟨hi₀,hb₀⟩ := hb.resolve_left h
      have hic := hp.mem_iff.mpr List.mem_cons_self
      refine ⟨Or.inr ⟨hi₀,hb₀,i,hp,by change b.low ≤ F.a i; omega⟩,?_⟩
      intro j hj
      have hjc := hp.mem_iff.mpr (List.mem_cons_of_mem i hj)
      have hne : i ≠ j := by
        intro he
        exact (List.nodup_cons.mp (hp.nodup_iff.mp F.matrix.nodup)).1 (he.symm ▸ hj)
      have := two F i j hic hjc hne
      have := hsize j hjc
      exact ⟨hjc,by omega⟩
  obtain ⟨hrem,ha⟩ := ha
  let p := fun i => pay (band b s) (profile (z i))
  have he (i : F.α) : p i = 250000*max 0 (z i).2 := by
    simp [p,pay,profile]
    omega
  have hh : total R (fun i => 250000*amount i) ≤ total R p := by
    apply total_le
    intro i hi
    have hc := (hz i hi).2.2
    rw [he]
    omega
  rw [sum_scale] at hh
  have hk := keep R p
  refine ⟨R,R.filter (fun i => decide (0 < p i)),fun i => profile (z i),
    hrem,List.filter_sublist,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hg⟩ := List.mem_filter.mp hi
    have hp : 0 < p i := of_decide_eq_true hg
    obtain ⟨ha',hz',_⟩ := hz i hi
    have hm : z i ∈ s.rates := by
      rcases hz' with h|h
      · rw [he,h] at hp; omega
      exact h
    exact ⟨List.mem_map.mpr ⟨z i,hm,rfl⟩,ha',(ha i hi).2,hp⟩
  · rw [demand]
    change 250000*s.need ≤ total (R.filter (fun i => decide (0 < p i))) p
    omega

theorem bill (hd : s.need ≤ revenue n s.price) (hs : goodRow b s = true) (hv : Inventory F m stock L)
    (hm : handles n m b = true)
    (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hq : Quotes F stock L m b s) :
    Bill F.C F.a (profiles s) b.last (band b s) := by
  obtain ⟨h₀,h₁,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
  have hx := star h₀ h₁ (hv.counts _ h₀ h₁)
  obtain ⟨R,z,hr,hz⟩ := hq
  apply assemble (amount:=fun i => income (stock i) s.price) hv.size hm hb
  have hh : ∀ i ∈ R, i ∈ F.C := by
    rcases hr with ⟨_,hp⟩|⟨_,j,hp,_⟩
    · exact fun i hi => hp.mem_iff.mpr hi
    · exact fun i hi => hp.mem_iff.mpr (List.mem_cons_of_mem j hi)
  refine ⟨R,z,?_,?_,?_⟩
  · exact hr.imp_right (fun ⟨h,i,hp,hi,_⟩ => ⟨h,i,hp,hi⟩)
  · rcases hr with ⟨_,hp⟩|⟨_,i,hp,hi,hcut,hq⟩
    · rw [total_perm hp] at hx; omega
    have hic := hp.mem_iff.mpr List.mem_cons_self
    have hu := hv.pureLines i hic
    rw [hi] at hu
    have hc := bound (hv.legal i hic) (afterCut hu hcut) hq
    rw [total_perm hp,cons_sum] at hx
    omega
  · intro i hi
    obtain ⟨ha,hrate,hu⟩ := hz i hi
    exact ⟨ha,hrate,bound (hv.legal i (hh i hi)) (hv.pureLines i (hh i hi)) hu⟩

end OrchardFan
#print axioms OrchardFan.reserves
#print axioms OrchardFan.star
#print axioms OrchardFan.afterCut
#print axioms OrchardFan.two
#print axioms OrchardFan.assemble
#print axioms OrchardFan.bill
