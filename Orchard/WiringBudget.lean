import Orchard.WiringCells
import Orchard.WiringEnumeration
import Orchard.WiringGain

/-!
# At most two ordinary reversals on odd positions

Two complementary sweeps of a common paired support have m+3 pair
moves in total. In each sweep the number of strict primary ascents
on alternating edges rises from zero to m. Thus m + 3q ≤ 2s for q
pair moves on odd positions out of s pair moves, in one-based notation.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {T : Finset α} {v : ℕ → α} {X Y : α → ℝ} {m i j q r : ℕ}

theorem Indexed.start (h : Indexed T (Before X Y) v) (ht : T.card = 2*m)
    (hx : Twice T X) : ascents m X v = 0 := by
  apply sum_eq_zero
  intro i hi
  simp only [up,h.paired hx ht (mem_range.mp hi),lt_self_iff_false,ite_false]

theorem Indexed.finish (h : Indexed T (Before Y X) v) (ht : T.card = 2*m)
    (hy : Twice T Y) : ascents m X v = m := by
  have hu : ∀ i ∈ range m, up X v i = 1 := by
    intro i hi
    have he := h.paired hy ht (mem_range.mp hi)
    have hi := mem_range.mp hi
    have hb := (h.order (2*i) (by omega) (2*i+1) (by omega)).mpr (by omega)
    unfold Before at hb
    have hl : X (v (2*i)) < X (v (2*i+1)) := by grind
    exact ite_eq_left hl
  rw [ascents,sum_const_nat hu,card_range,mul_one]

theorem Schedule.budget (hs : Schedule T X Y v i j q)
    (ht : T.card = 2*m) (hy : Twice T Y) :
    m + 3*q ≤ ascents m X v + 2*i := by
  induction hs with
  | done h =>
    rw [h.finish ht hy]
  | pair hm _ ih =>
    rw [ht] at hm
    have := gain_pair hm
    omega
  | triple hm _ ih =>
    rw [ht] at hm
    have := gain_triple hm
    omega

structure Limited (T : Finset α) (X Y : α → ℝ) (m s t q : ℕ) : Prop where
  budget : m+3*q ≤ 2*s
  schedule : ∃ v, Indexed T (Before X Y) v ∧ Schedule T X Y v s t q

def Bounded (T : Finset α) (X Y : α → ℝ) (m r : ℕ) : Prop :=
  ∃ s₁ s₂ t₁ t₂ q₁ q₂ : ℕ, s₁+s₂ = m+3 ∧ t₁+t₂ = r ∧ q₁+q₂ ≤ 2 ∧
    Limited T X Y m s₁ t₁ q₁ ∧ Limited T (-X) Y m s₂ t₂ q₂

variable [DecidableEq α]

theorem Run.limited (h : Run T X Y i j)
    (ht : T.card = 2*m) (hm : 0 < m) (hi : Separates T X Y)
    (hx : Twice T X) (hy : Twice T Y) :
    ∃ q, Limited T X Y m ((needs T X Y).card / 2 + i) j q := by
  obtain ⟨v,hv⟩ := hi.indexed (card_pos.mp (by omega))
  obtain ⟨q,hq⟩ := h.schedule hv
  have hb := hq.budget ht hy
  rw [hv.start ht hx] at hb
  exact ⟨q,by omega,v,hv,hq⟩

theorem TwoRuns.bounded (h : TwoRuns T X Y r)
    (ht : T.card = 2*m) (hm : 0 < m) (hi : Separates T X Y)
    (hx : Twice T X) (hy : Twice T Y) : Bounded T X Y m r := by
  obtain ⟨e₁,e₂,t₁,t₂,he,_,hr,hn,h₁,h₂⟩ := h
  obtain ⟨q₁,ha⟩ := h₁.limited ht hm hi hx hy
  obtain ⟨q₂,hb⟩ := h₂.limited ht hm hi.neg hx.neg hy
  have := h₁.parity
  have := h₂.parity
  have := ha.budget
  have := hb.budget
  exact ⟨_,_,_,_,_,_,by omega,hr,by omega,ha,hb⟩

omit [DecidableEq α] in
theorem limited_eight {s₁ s₂ t₁ t₂ q₁ q₂ : ℕ}
    (ha : Limited T X Y 8 s₁ t₁ q₁) (hb : Limited T (-X) Y 8 s₂ t₂ q₂)
    (hs : s₁+s₂ = 11) :
    (q₁ = 0 ∨ q₂ = 0) ∧
    (q₁+q₂ = 2 → ((s₁ = 4 ∧ s₂ = 7) ∨ (s₁ = 7 ∧ s₂ = 4))) := by
  have := ha.budget
  have := hb.budget
  omega

omit [DecidableEq α] in
theorem limited_nine {s₁ s₂ t₁ t₂ q₁ q₂ : ℕ}
    (ha : Limited T X Y 9 s₁ t₁ q₁) (hb : Limited T (-X) Y 9 s₂ t₂ q₂)
    (hs : s₁+s₂ = 12) :
    q₁ ≤ 1 ∧ q₂ ≤ 1 ∧ (q₁+q₂ = 2 → s₁ = 6 ∧ s₂ = 6) := by
  have := ha.budget
  have := hb.budget
  omega

theorem Paired.bounded {U : Finset (Cell m)} (h : Paired U) (hm : 0 < m)
    (hr : TwoRuns U cellX cellY r) : Bounded U cellX cellY m r := by
  have hx (a b : Cell m) : cellX a = cellX b ↔ a.1 = b.1 := by
    simp [cellX,Fin.ext_iff]
  have hy (a b : Cell m) : cellY a = cellY b ↔ a.2 = b.2 := by
    simp [cellY,Fin.ext_iff]
  apply hr.bounded h.size hm
  · exact fun a _ b _ he hf => Prod.ext ((hx _ _).mp he) ((hy _ _).mp hf)
  · intro a _
    simpa only [hx] using h.rows a.1
  intro a _
  simpa only [hy] using h.columns a.2

theorem Candidate.bounded (h : Candidate m r) (hm : 0 < m) :
    ∃ U : Finset (Cell m), Paired U ∧ TwoRuns U cellX cellY r ∧ Bounded U cellX cellY m r := by
  obtain ⟨U,hu,hr⟩ := h
  exact ⟨U,hu,hr,hu.bounded hm hr⟩

end Orchard.Wiring

namespace Orchard.Small
open Wiring
variable {S : Finset Point}

theorem bounded_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    ∃ U : Finset (Cell 8), Wiring.Paired U ∧ TwoRuns U cellX cellY 31 ∧ Bounded U cellX cellY 8 31 :=
  (candidate_18 hn ht).bounded (by decide)

theorem bounded_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    ∃ U : Finset (Cell 9), Wiring.Paired U ∧ TwoRuns U cellX cellY 41 ∧ Bounded U cellX cellY 9 41 :=
  (candidate_20 hn ht).bounded (by decide)

end Orchard.Small

#print axioms Orchard.Wiring.Schedule.budget
#print axioms Orchard.Wiring.TwoRuns.bounded
#print axioms Orchard.Wiring.limited_eight
#print axioms Orchard.Wiring.limited_nine
#print axioms Orchard.Small.bounded_18
#print axioms Orchard.Small.bounded_20
