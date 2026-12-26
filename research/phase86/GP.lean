import research.phase86.Core
import Mathlib.Analysis.Real.Sqrt

/-! Phase 8.6, §5.2. Directed pole edges and capacities of ordered pole triples.
    No spectral theorem is needed. A ticket identifies an incidence of a label
    with an allowed axis. The two orientations cost two tickets per incidence.
    The first edge of a center can be chosen on its shortest physical axis. -/

namespace OrchardAudit86.GP
open Finset
noncomputable section

variable {C P T : Type*} [DecidableEq P]

def fibre {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (b : β) :=
  s.filter (fun x => f x = b)

theorem fibre_total {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (t : Finset β) (h : ∀ x ∈ s, f x ∈ t) :
    ∑ y ∈ t, ((fibre s f y).card : ℝ) = s.card := by
  simpa [fibre] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℝ))

/-- Each center has an ordered triple of poles and three directed incidence
tickets. The geometric input "two actual labels determine a true line" is
needed only for the two pairs involving the first ticket. -/
structure PoleTable (C P T : Type*) where
  poles : Finset P
  tickets : Finset T
  edge : T × Bool → P × P
  tri : C → P × P × P
  a : C → T × Bool
  b : C → T × Bool
  c : C → T × Bool

namespace PoleTable

variable (g : PoleTable C P T)

def oriented := g.tickets ×ˢ ({false,true} : Finset Bool)
def E (i j : P) := fibre g.oriented g.edge (i,j)
def rows (s : Finset C) (i j k : P) := fibre s g.tri (i,j,k)

/-- Broken incidence assignments, non-triangles, or repeated lines are
excluded by the explicit fields below. No numerical triangle bound is assumed. -/
structure Valid (s : Finset C) (L : ℝ) : Prop where
  endpoints : ∀ e ∈ g.oriented, g.edge e ∈ g.poles ×ˢ g.poles
  vertices : ∀ x ∈ s, g.tri x ∈ g.poles ×ˢ (g.poles ×ˢ g.poles)
  first : ∀ x ∈ s, g.a x ∈ g.E (g.tri x).1 (g.tri x).2.1
  second : ∀ x ∈ s, g.b x ∈ g.E (g.tri x).2.1 (g.tri x).2.2
  third : ∀ x ∈ s, g.c x ∈ g.E (g.tri x).2.2 (g.tri x).1
  short : ∀ x ∈ s, ((g.E (g.tri x).1 (g.tri x).2.1).card : ℝ) ≤ L
  unique : ∀ x ∈ s, ∀ y ∈ s, g.a x = g.a y → g.b x = g.b y ∨ g.c x = g.c y → x = y

variable {g} {s : Finset C} {L : ℝ}

theorem mass (h : g.Valid s L) :
    (∑ i ∈ g.poles, ∑ j ∈ g.poles, ((g.E i j).card : ℝ)) = 2 * g.tickets.card := by
  have e := fibre_total g.oriented g.edge _ h.endpoints
  rw [sum_product] at e
  unfold E
  rw [e]
  simp [oriented,card_product,mul_comm]

theorem pair_cap (h : g.Valid s L) (i j k : P) :
    (g.rows s i j k).card ≤ (g.E i j).card * (g.E j k).card ∧
    (g.rows s i j k).card ≤ (g.E i j).card * (g.E k i).card := by
  constructor
  · rw [← card_product]
    apply card_le_card_of_injOn (fun x => (g.a x, g.b x))
    · intro x hx
      obtain ⟨hs,ht⟩ := mem_filter.mp hx
      have ha := h.first x hs
      have hb := h.second x hs
      rw [ht] at ha hb
      exact mem_product.mpr ⟨ha,hb⟩
    · intro x hx y hy heq
      exact h.unique x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (congrArg Prod.fst heq) (.inl (congrArg Prod.snd heq))
  · rw [← card_product]
    apply card_le_card_of_injOn (fun x => (g.a x, g.c x))
    · intro x hx
      obtain ⟨hs,ht⟩ := mem_filter.mp hx
      have ha := h.first x hs
      have hc := h.third x hs
      rw [ht] at ha hc
      exact mem_product.mpr ⟨ha,hc⟩
    · intro x hx y hy heq
      exact h.unique x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (congrArg Prod.fst heq) (.inr (congrArg Prod.snd heq))

theorem row_cap (h : g.Valid s L) (hL : 0 ≤ L) (i j k : P) :
    ((g.rows s i j k).card : ℝ) ≤ Real.sqrt L *
      (Real.sqrt (g.E i j).card * (Real.sqrt (g.E j k).card * Real.sqrt (g.E k i).card)) := by
  by_cases hn : (g.rows s i j k).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    have ha := h.short x hs
    rw [ht] at ha
    change ((g.E i j).card : ℝ) ≤ L at ha
    obtain ⟨hb,hc⟩ := pair_cap h i j k
    have h₁ : ((g.rows s i j k).card : ℝ)^2 ≤
        ((g.E i j).card * (g.E j k).card : ℝ) *
        ((g.E i j).card * (g.E k i).card : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hb hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    refine h₁.trans ?_
    calc
      _ = ((g.E i j).card : ℝ) * ((g.E i j).card * ((g.E j k).card * (g.E k i).card)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

theorem local_sq (h : g.Valid s L) (hL : 0 ≤ L) :
    (s.card : ℝ)^2 ≤ L * (2 * g.tickets.card)^3 := by
  let u := fun i j => Real.sqrt (g.E i j).card
  have hw : ∑ i ∈ g.poles, ∑ j ∈ g.poles, u i j ^ 2 ≤ 2 * g.tickets.card := by
    simp only [u,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (mass h).le
  have bound := gp_ledger g.poles u (fun i j k => (g.rows s i j k).card)
    (Real.sqrt L) (2 * g.tickets.card) hw
    (fun _ _ _ _ _ _ => Nat.cast_nonneg _) (fun i _ j _ k _ => row_cap h hL i j k)
  have cnt := fibre_total s g.tri _ h.vertices
  simp only [sum_product] at cnt
  unfold rows at bound
  rw [cnt,Real.sq_sqrt hL] at bound
  exact bound

theorem local_bound (h : g.Valid s L) (hL : 0 ≤ L) {w : ℝ}
    (hw : (g.tickets.card : ℝ) ≤ w) :
    (s.card : ℝ) ≤ Real.sqrt (L * (2 * w)^3) := by
  apply Real.le_sqrt_of_sq_le
  exact (local_sq h hL).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) 3) hL)

end PoleTable

#print axioms fibre_total
#print axioms PoleTable.mass
#print axioms PoleTable.pair_cap
#print axioms PoleTable.row_cap
#print axioms PoleTable.local_sq
#print axioms PoleTable.local_bound

end
end OrchardAudit86.GP
