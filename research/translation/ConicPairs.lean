import research.translation.VoteExistence
import Orchard.ConicCover
import Orchard.CoarseTail

/-! A conic pair budget without a clean-pivot hypothesis. Each ordered pair
on the conic can pay for only one exterior pivot, even with overlapping strips. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Quantization
open OrchardTail (Pivot)
open OrchardLosses (total)
variable {S T X : Finset Point} {p : Point} {Q : Quad}

def paired (S X : Finset Point) (p x : Point) : Prop :=
  ∃ y ∈ X, Regular S p x y

def missed (S X : Finset Point) (p : Point) :=
  X.filter fun x => ¬ paired S X p x

theorem strip_missed (h : StripPath S p T) (hq : Q.LineFree) (hp : ¬ Q.On p) :
    (missed S (Q.trace S) p ∩ T).card ≤ 6 := by
  let A := missed S (Q.trace S) p
  have hon x (hx : x ∈ A ∩ T) : Q.On x :=
    (Quad.mem_trace.mp (mem_filter.mp (mem_inter.mp hx).1).1).2
  have ht x (hx : x ∈ A ∩ T) := (mem_inter.mp hx).2
  rcases h.classify with ⟨F,hF,hl⟩ | ⟨l,m,hl,hm,hu⟩ | ⟨P,hP,_,_,hs⟩ |
      ⟨P,hP,hp',l,hl,_,hs,_⟩
  · exact Quad.six hF.1 hl hq.nonzero (fun x hx => ⟨hF.2.2 x (ht x hx),hon x hx⟩)
  · exact (hq.two_lines hl hm hon (fun x hx => hu x (ht x hx))).trans (by decide)
  · by_cases hd : ∃ x, ¬ (P.On x ↔ Q.On x)
    · exact (hq.common_le_four hP hd (A := A ∩ T)
        (fun x hx => ⟨hon x hx,(Quad.mem_trace.mp (hs (ht x hx))).2⟩)).trans (by decide)
    push Not at hd
    have he : A ∩ T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨y,hy,hr⟩ := h.pairs x (ht x hx)
      exact (mem_filter.mp (mem_inter.mp hx).1).2 ⟨y,Quad.mem_trace.mpr
        ⟨hr.r_mem,(hd y).mp (Quad.mem_trace.mp (hs hy)).2⟩,hr⟩
    change (A ∩ T).card ≤ 6
    simp [he]
  exact hq.line_and_conic hP hl ⟨p,fun he => hp (he.mp hp')⟩ hon
    (fun x hx => hs x (ht x hx))

theorem missed_le (c : System S) (hc : c.Paths) (hq : Q.LineFree)
    (hp : p ∈ S \ Q.trace S) :
    ((missed S (Q.trace S) p).card : ℤ) ≤ (c.pivot p).charge := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
  have ho : ¬Q.On p := fun he => hn (Quad.mem_trace.mpr ⟨hs,he⟩)
  let A := missed S (Q.trace S) p
  have ha : A ⊆ S.erase p := by
    intro x hx
    have he := (mem_filter.mp hx).1
    exact mem_erase.mpr ⟨fun e => hn (e ▸ he),Q.trace_subset S he⟩
  have ht := OrchardLosses.total_le (c.strips p)
    (f := fun T => ((A ∩ T).card : ℤ)) (g := fun _ => 8) (by
      intro T ht
      have h : (A ∩ T).card ≤ 6 := strip_missed (hc p hs T ht) hq ho
      omega)
  rw [OrchardLosses.total_const] at ht
  rw [Pivot.charge,System.count]
  have := c.charge_subset ha
  change (A.card : ℤ) ≤ _
  omega

theorem pair_budget (S X : Finset Point) :
    ∑ p ∈ S \ X, (X.filter (paired S X p)).card ≤ X.card * (X.card - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ X, (X.card - 1) := by
      apply sum_le_sum
      intro x hx
      rw [← card_filter,← card_erase_of_mem hx]
      apply mate_bound (S := S) x
      intro p hp
      obtain ⟨y,hy,hr⟩ := (mem_filter.mp hp).2
      exact ⟨y,mem_erase.mpr ⟨hr.qr.symm,hy⟩,hr.swap⟩
    _ = _ := by simp

theorem conic_product (c : System S) (hc : c.Paths) (hq : Q.LineFree) :
    let q : ℤ := (Q.trace S).card
    q * (S.card - 2*q + 1) ≤ total c.pivots Pivot.charge := by
  let X := Q.trace S
  have hs : X ⊆ S := Q.trace_subset S
  have hsplit : ∑ p ∈ S \ X, (X.filter (paired S X p)).card +
      ∑ p ∈ S \ X, (missed S X p).card = (S \ X).card * X.card := by
    rw [← sum_add_distrib]
    simp only [missed,card_filter_add_card_filter_not,sum_const,smul_eq_mul]
  have hm : (↑(∑ p ∈ S \ X, (missed S X p).card) : ℤ) ≤ total c.pivots Pivot.charge := by
    rw [Nat.cast_sum]
    apply le_trans _ (c.subset_charge (A := S \ X) sdiff_subset)
    exact sum_le_sum fun p hp => missed_le c hc hq hp
  have he := card_sdiff_add_card_eq_card hs
  have hp := pair_budget S X
  rw [Nat.mul_sub_one] at hp
  have ht : (S \ X).card * X.card + X.card ≤
      X.card * X.card + ∑ p ∈ S \ X, (missed S X p).card := by
    have := Nat.le_mul_self X.card
    omega
  have he' : ((S \ X).card : ℤ) + X.card = S.card := by exact_mod_cast he
  have ht' : ((S \ X).card : ℤ) * X.card + X.card ≤
      (X.card : ℤ) * X.card + ↑(∑ p ∈ S \ X, (missed S X p).card) := by exact_mod_cast ht
  change (X.card : ℤ) * (S.card - 2*X.card + 1) ≤ _
  rw [← he']
  linarith only [ht',hm]

theorem real_conic_product (hs : Dual.Spans S) (hn : maxLine S + 6 < S.card)
    (hq : Q.LineFree) :
    let q : ℤ := (Q.trace S).card
    q * (S.card - 2*q + 1) ≤ 90 * (defects S : ℤ) := by
  obtain ⟨c,_,hb⟩ := Votes.real_budget hs hn
  exact (conic_product c.system c.paths hq).trans (by omega)

#print axioms real_conic_product

end Orchard.RealRows.Quantization
