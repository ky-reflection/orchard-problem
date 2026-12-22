import Orchard.FamilyExtra

/-!
# A strip quote with a separate allowance on each smooth set

A common bound is used through size z. From size z to the population
cap the extra allowance is inversely proportional to the number of
pivots that could claim it. A second claim at the same pivot and on
the same set is unnecessary.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form)
open Orchard.Dual (Spans)

def ReturnBound (S : Finset Point) (q : Quote) (g : ℕ → ℕ → ℕ) : Prop :=
  ∀ {p : Point} {d : Run} {F : Form ℝ}, d.Valid S p → d.Traced S p →
    Supports p d.partners F → F.noLine → ∀ (f : Point → ℕ),
    (∀ x ∈ d.partners, f x ≠ 0 →
      ∃ e j, Interior S x p e j ∧ 0 < j ∧ j+3 < e.m ∧ f x ≤ e.m) →
    ∀ A, (smoothSet S F).card ≤ A → (∑ x ∈ d.partners, q.score (f x)) ≤ g A d.m

structure FamilyQuote (q : Quote) (g : ℕ → ℕ → ℕ) (z D : ℕ) : Prop where
  lower : q.cap ≤ q.price
  holes : 8*(q.price+q.cap) ≤ q.allowance
  limit : z ≤ q.population
  close : q.population ≤ z+18
  high : ∀ m, 5 ≤ m → 2*m*q.cap + 40*q.price ≤ q.allowance + (2*m-8)*q.score m
  line : ∀ m, 5 ≤ m → m ≤ q.sides →
    2*m*q.price + 2*m*q.cap ≤ q.allowance + (2*m-8)*q.score m
  curve : ∀ A m, z ≤ A → A ≤ q.population → q.sides < m → 5 ≤ m → 2*m+4 ≤ A →
    2*m*q.price + g A m ≤ q.allowance + D*(A-z)/A + (2*m-8)*q.score m
  twice : ∀ m, q.sides < m → 5 ≤ m → 2*m+4 ≤ q.population →
    q.population*(q.price+q.cap) ≤ 2*q.allowance + (2*m-8)*q.score m

namespace ArrangementRuns

variable {S : Finset Point} {p : Point} {d : Run} {F : Form ℝ}
    {q : Quote} {g : ℕ → ℕ → ℕ} {z D : ℕ} (c : ArrangementRuns S)

theorem support_twice (ha : FamilyQuote q g z D)
    (hb : (smoothSet S F).card ≤ q.population)
    (h : d.Valid S p) (ht : d.Traced S p) (hd : d ∈ c.runs p)
    (hf : Supports p d.partners F) (hl : F.noLine)
    (hm : q.sides < d.m) (hn : 2*d.m+4 ≤ q.population) :
    (∑ x ∈ smoothSet S F, c.entry q p x) ≤ 2*q.allowance := by
  have ht' (x : Point) (_ : x ∈ smoothSet S F) :
      c.entry q p x + q.score (c.height p x) ≤ q.price+q.cap := by
    have := q.small (c.height x p)
    have := q.small (c.height p x)
    unfold entry
    split <;> omega
  have hi := sum_le_sum ht'
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hi
  have hs : d.partners ⊆ smoothSet S F := subset_union_left.trans (h.row_smooth hf hl)
  have he := (c.own_score q h ht hd).trans (sum_le_sum_of_subset hs)
  have := (Nat.mul_le_mul_right (q.price+q.cap) hb).trans (ha.twice _ hm h.five hn)
  omega

theorem support_charge (ha : FamilyQuote q g z D) (hg : ReturnBound S q g)
    (hb : (smoothSet S F).card ≤ q.population)
    (hh : p ∉ highPoints S)
    (h : d.Valid S p) (ht : d.Traced S p) (ho : d.OneSided S) (hd : d ∈ c.runs p)
    (hf : Supports p d.partners F) (hl : F.noLine) (hm : q.sides < d.m) :
    InBudget (c.entry q p) q.allowance (supplement z D) (atPoint S z p) d := by
  have hx := h.four_smooth_rows ho hf hl
  rw [h.card] at hx
  have hh₁ := c.entry_clean_basic q hh ha.lower h
  have hh₂ := c.own_score q h ht hd
  have hh₃ := hg h ht hf hl (fun x => c.height x p) (by
    intro x _ hn
    obtain ⟨e,j,hj,h₀,h₁,he⟩ := c.height_at hn
    exact ⟨e,j,hj,h₀,h₁,he.le⟩)
  by_cases hz : (smoothSet S F).card ≤ z
  · left
    have he := hh₃ z hz
    have hu := ha.curve z d.m le_rfl ha.limit hm h.five (hx.trans hz)
    rw [Nat.sub_self,mul_zero,Nat.zero_div] at hu
    omega
  have hp : p ∈ smoothSet S F := h.row_smooth hf hl (mem_union_right _
    (show p ∈ d.rows p by simp [Run.rows]))
  have hi : smoothSet S F ∈ atPoint S z p :=
    mem_filter.mpr ⟨mem_labels.mpr ⟨F,⟨hf.1,hl,by omega⟩,rfl⟩,hp⟩
  refine Or.inr ⟨_,hi,subset_union_left.trans (h.row_smooth hf hl),?_,
    c.support_twice ha hb h ht hd hf hl hm (hx.trans hb)⟩
  have he := hh₃ _ le_rfl
  have hu := ha.curve _ _ (by omega) hb hm h.five hx
  unfold supplement
  omega

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.ArrangementRuns.support_twice
#print axioms Orchard.RealRows.ArrangementRuns.support_charge
