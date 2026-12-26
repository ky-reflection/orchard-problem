import research.phase86.GPSTData
import Orchard.WiringEnumeration
import Mathlib.Tactic.LinearCombination

/- Sweep in the dual plane. A primal point (m,b) is the line y = m*t+b.
   The variable order breaks ties by slope. A comparison can change only once. -/
noncomputable section
open scoped Classical
namespace OrchardAudit86.Sweep
open Finset Orchard Orchard.Wiring Orchard.RealRows.TheoremC

variable {A : Type}

structure Lines (A : Type) where
  labels : Finset A
  m : A → ℝ
  b : A → ℝ
  separate : Separates labels m b

namespace Lines
variable (s : Lines A)

def y (t : ℝ) (p : A) := s.m p * t + s.b p
def below (p : A) (t : ℝ) := rank s.labels (s.y t) s.m p
def floorAt (t z : ℝ) := (s.labels.filter fun a => s.y t a < z).card
def hits (t z : ℝ) := s.labels.filter fun a => s.y t a = z

theorem compare_up (p q : A) {t u : ℝ} (h : t ≤ u) (hm : s.m p ≤ s.m q)
    (e : Before (s.y t) s.m p q) : Before (s.y u) s.m p q := by
  have k := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)
  unfold Before y at *
  rcases e with e|⟨e,a⟩
  · left; nlinarith only [e,k]
  · have : s.m p * u + s.b p ≤ s.m q * u + s.b q := by nlinarith only [e,k]
    exact this.eq_or_lt.elim (fun e => Or.inr ⟨e,a⟩) Or.inl

theorem compare_down (p q : A) {t u : ℝ} (h : t ≤ u) (hm : ¬ s.m p ≤ s.m q)
    (e : Before (s.y u) s.m p q) : Before (s.y t) s.m p q := by
  have k := mul_nonneg (sub_nonneg.mpr (lt_of_not_ge hm).le) (sub_nonneg.mpr h)
  unfold Before y at *
  rcases e with e|⟨_,a⟩
  · left; nlinarith only [e,k]
  exact (hm a.le).elim

def changed (p q : A) (t : ℝ) : Prop :=
  if s.m p ≤ s.m q then Before (s.y t) s.m p q else ¬ Before (s.y t) s.m p q

def age (q : A) (t : ℝ) := (s.labels.filter fun p => s.changed p q t).card

theorem age_le (q : A) (t : ℝ) : s.age q t ≤ s.labels.card := card_filter_le _ _

theorem age_mono (q : A) : Monotone (s.age q) := by
  intro t u h
  apply card_le_card
  intro p hp
  obtain ⟨hp,a⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  unfold changed at *
  split_ifs at a ⊢ with hm
  · exact s.compare_up p q h hm a
  · exact fun b => a (s.compare_down p q h hm b)

theorem drift (q : A) {t u : ℝ} (h : t ≤ u) :
    s.below q t + s.age q t ≤ s.below q u + s.age q u ∧
    s.below q u + s.age q t ≤ s.below q t + s.age q u := by
  unfold below rank age
  simp only [card_filter, ← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro p hp <;>
    have h1 := s.compare_up p q h <;> have h2 := s.compare_down p q h <;>
    unfold changed <;> split_ifs <;> first | omega | tauto

theorem ordered (t : ℝ) : Set.InjOn (fun p => s.below p t) ↑s.labels := by
  have e : Separates s.labels (s.y t) s.m := by
    intro p hp q hq eq em
    apply s.separate p hp q hq em
    unfold y at eq
    rw [em] at eq
    linarith
  intro p hp q hq h
  rcases e.cases hp hq with a|b|c
  · exact a
  · exact ((rank_lt hp b).ne h).elim
  · exact ((rank_lt hq c).ne h.symm).elim

theorem ties {t z : ℝ} {p : A} (eq : s.y t p = z) :
    s.floorAt t z ≤ s.below p t ∧ s.below p t ≤ s.floorAt t z + (s.hits t z).card := by
  constructor
  · apply card_le_card
    intro q hq
    obtain ⟨hq,a⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,Or.inl (eq.symm ▸ a : s.y t q < s.y t p)⟩
  · apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro q hq
    obtain ⟨hq,a⟩ := mem_filter.mp hq
    rcases a with lt|⟨e,_⟩
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hq,lt.trans_eq eq⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hq,e.trans eq⟩))

def events (E : Finset Point) : GP.Rich.Sweep A where
  labels := s.labels
  events := E
  hit a := E.filter fun p => s.y p.1 a = p.2
  sub _ _ := filter_subset _ _

theorem pair (E : Finset Point) : (s.events E).pair 1 := by
  intro p q hpq
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨h1,ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨h2,hb,hb'⟩ := mem_filter.mp hb
  have get (a : A) (p : Point) (hp : p ∈ (s.events E).hit a) :
      s.m a * p.1 + s.b a = p.2 := (mem_filter.mp hp).2
  replace ha := get a p ha
  replace hb := get b p hb
  replace ha' := get a q ha'
  replace hb' := get b q hb'
  have ne : p.1 ≠ q.1 := by
    intro e
    rw [e] at ha
    exact hpq (Prod.ext e (ha.symm.trans ha'))
  have ab : (s.m a - s.m b)*(p.1-q.1) = 0 := by
    linear_combination ha - ha' - hb + hb'
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ab).resolve_right (sub_ne_zero.mpr ne))
  apply s.separate a h1 b h2 eq
  rw [eq] at ha
  linarith

theorem ranking [Nonempty A] (E : Finset Point) : Nonempty ((s.events E).Ranking 1) := by
  let S := s.events E
  let n := s.labels.card
  let v : ℕ → A := fun i => if hi : i < n then (s.labels.equivFin.symm ⟨i,hi⟩).val
                            else Classical.arbitrary _
  have inside (i) (hi : i ∈ range n) : v i ∈ s.labels := by
    simp only [v,dite_eq_left (mem_range.mp hi)]
    exact Subtype.property _
  have hv : Set.InjOn v ↑(range n) := by
    intro i hi j hj eq
    simp only [v,dite_eq_left (mem_range.mp hi),dite_eq_left (mem_range.mp hj)] at eq
    exact congrArg Fin.val (s.labels.equivFin.symm.injective (Subtype.ext eq))
  have sur (a) (ha : a ∈ s.labels) : ∃ i ∈ range n, v i = a := by
    let i := s.labels.equivFin ⟨a,ha⟩
    have hi : i.val < n := i.isLt
    exact ⟨i.val,mem_range.mpr hi,by simp [v,hi,i]⟩
  obtain ⟨pt,inj,hpt,honto,mono⟩ := samples E
  let w := fun t : ℕ => (s.hits (pt t).1 (pt t).2).card
  have volume : ∑ t ∈ range E.card, w t ≤ S.I := by
    unfold w hits GP.Rich.Sweep.I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro a ha
    rw [← card_filter]
    apply card_le_card_of_injOn pt
    · intro t ht
      obtain ⟨ht,e⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hpt t (mem_range.mp ht),e⟩
    exact inj.mono (filter_subset _ _)
  have total : (∑ i ∈ range n, s.age (v i) (pt E.card).1) ≤ 1 * S.labels.card ^ 2 := by
    have h := sum_le_card_nsmul (range n) (fun i => s.age (v i) (pt E.card).1) n
      (fun i _ => s.age_le _ _)
    simp only [smul_eq_mul,card_range] at h
    rw [one_mul,sq]
    exact h
  refine ⟨⟨range n, (card_range n).le, fun i => S.hit (v i),
    (fun i hi => mem_image_of_mem _ (inside i hi)), pt, fun t => s.floorAt (pt t).1 (pt t).2,
    w, volume, fun i t => s.below (v i) (pt t).1, fun i t => s.age (v i) (pt t).1,
    fun t i hi j hj e => hv hi hj (s.ordered _ (inside i hi) (inside j hj) e),
    total, fun i _ _ _ h => s.age_mono _ (mono h), fun i _ _ _ h => s.drift _ (mono h), ?_⟩⟩
  intro X hx p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := sur a ha
  obtain ⟨he,ey⟩ := mem_filter.mp hp
  obtain ⟨t,ht,rfl⟩ := honto p he
  exact ⟨i,hi,rfl,t,ht,rfl,s.ties ey⟩

end Lines
#print axioms Lines.compare_up
#print axioms Lines.compare_down
#print axioms Lines.age_le
#print axioms Lines.age_mono
#print axioms Lines.drift
#print axioms Lines.ordered
#print axioms Lines.ties
#print axioms Lines.pair
#print axioms Lines.ranking
end OrchardAudit86.Sweep
