import Orchard.CrossHeight
import Orchard.ClipEndpoints

/-!
# Point-pair prices and the two ends of a strip

A pair uses the full charge at its first point, plus the score
of its reverse direction and minus its own score. The two scores
will cancel in the total over ordered pairs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

structure Quote where
  price : ℕ
  top : ℕ
  base : ℕ
  sides : ℕ
  population : ℕ
  allowance : ℕ

namespace Quote

def cap (a : Quote) := a.top-a.base

def score (a : Quote) (n : ℕ) := clipValue a.top a.base n

theorem small (a : Quote) (n : ℕ) : a.score n ≤ a.cap := by
  unfold score clipValue cap
  omega

theorem mono (a : Quote) {m n : ℕ} (h : m ≤ n) : a.score m ≤ a.score n := by
  unfold score clipValue
  omega

def localBound (a : Quote) (m : ℕ) :=
  min (2*m*a.cap) (4*a.cap + clipTrim a.population m 1 a.top a.base)

def Checks (a : Quote) : Prop :=
  a.cap ≤ a.price ∧ 8*(a.price+a.cap) ≤ a.allowance ∧
  (∀ m, 5 ≤ m →
    2*m*a.cap ≤ a.allowance + (2*m-8)*a.score m) ∧
  (∀ m, 5 ≤ m → m ≤ a.sides →
    2*m*a.price + 2*m*a.cap ≤ a.allowance + (2*m-8)*a.score m) ∧
  ∀ m, 5 ≤ m → 2*m+4 ≤ a.population →
    2*m*a.price + a.localBound m ≤ a.allowance + (2*m-8)*a.score m

end Quote

namespace ArrangementRuns

open OrchardPlane (Form)
open Orchard.Dual (Spans)

variable {S : Finset Point} {d : Run} {p x : Point} (c : ArrangementRuns S) (a : Quote)

def entry (p x : Point) :=
  (if p ∈ highPoints S then 0 else a.price) + a.score (c.height x p) - a.score (c.height p x)

theorem entry_le (p x : Point) : c.entry a p x ≤ a.price+a.cap := by
  have := a.small (c.height x p)
  unfold entry
  split <;> omega

theorem own_score (h : d.Valid S p) (ht : d.Traced S p) (hd : d ∈ c.runs p) :
    (2*d.m-8)*a.score d.m ≤ ∑ x ∈ d.partners, a.score (c.height p x) := by
  have := h.five
  apply h.trimmed (fun x => a.score (c.height p x)) (t := 2) (by omega)
  intro i hi
  obtain ⟨hq,hr⟩ := Run.deep_pair h ht hi
  exact ⟨a.mono (c.height_ge hd hq),a.mono (c.height_ge hd hr)⟩

theorem reverse_bound (h : d.Valid S p) :
    (∑ x ∈ d.partners, a.score (c.height x p)) ≤ 2*d.m*a.cap := by
  have hh := sum_le_sum (s := d.partners) fun x _ => a.small (c.height x p)
  rwa [sum_const,smul_eq_mul,h.card] at hh

theorem reverse_score (h : d.Valid S p) (ht : d.Traced S p) (hs : Spans S)
    {F : Form ℝ} (hf : Supports p d.partners F) (hl : F.noLine)
    (ha : (smoothSet S F).card ≤ a.population) :
    (∑ x ∈ d.partners, a.score (c.height x p)) ≤ a.localBound d.m := by
  refine le_min (c.reverse_bound a h) ?_
  have hu := h.sum_clipped_one hs hf hl (c.reciprocal p d) (fun x _ => c.reciprocal_cross p d x)
    a.top a.base a.population ha
  let saving (x : Point) := a.score (c.reciprocal p d x) + a.cap - a.score (c.height x p)
  have he (x : Point) :
      saving x + a.score (c.height x p) = a.score (c.reciprocal p d x) + a.cap :=
    Nat.sub_add_cancel (by have := a.small (c.height x p); omega)
  have hx (x : Point) (hi : d.Inside S p x) : a.cap ≤ saving x := by
    unfold saving reciprocal
    rw [ite_eq_left hi]
    omega
  have hm := h.five
  have hb := h.trimmed saving (t := 1) (r := a.cap) (by omega) (fun i hi =>
    ⟨hx _ (Run.inside_pair h ht hi).1,hx _ (Run.inside_pair h ht hi).2⟩)
  simp only [mul_one] at hb
  have hh := sum_congr (s₁ := d.partners) rfl (fun x _ => he x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,h.card] at hh
  have hm' : (2*d.m-4)*a.cap+4*a.cap=2*d.m*a.cap := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  unfold Quote.score at hh ⊢
  omega

theorem entry_clean_basic (he : p ∉ highPoints S) (ha : a.cap ≤ a.price) (h : d.Valid S p) :
    (∑ x ∈ d.partners, c.entry a p x) + (∑ x ∈ d.partners, a.score (c.height p x)) =
      2*d.m*a.price + (∑ x ∈ d.partners, a.score (c.height x p)) := by
  have hh (x : Point) : c.entry a p x + a.score (c.height p x) =
      a.price + a.score (c.height x p) := by
    rw [entry,ite_eq_right he]
    exact Nat.sub_add_cancel (by have := a.small (c.height p x); omega)
  rw [← sum_add_distrib,sum_congr rfl (fun x _ => hh x),sum_add_distrib,sum_const,smul_eq_mul,h.card]

theorem entry_high_basic (he : p ∈ highPoints S)
    (ha : ∀ m, 5 ≤ m → 2*m*a.cap ≤ a.allowance + (2*m-8)*a.score m) (h : d.Valid S p)
    (ht : d.Traced S p) (hd : d ∈ c.runs p) :
    (∑ x ∈ d.partners, c.entry a p x) ≤ a.allowance := by
  have hb (x : Point) : c.entry a p x + a.score (c.height p x) ≤ a.cap := by
    rw [entry,ite_eq_left he]
    have := a.small (c.height x p)
    have := a.small (c.height p x)
    omega
  have hu := sum_le_sum (s := d.partners) fun x _ => hb x
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.card] at hu
  have := c.own_score a h ht hd
  have := ha d.m h.five
  omega

theorem entry_clean (he : p ∉ highPoints S) (ha : a.Checks) (h : d.Valid S p) :
    (∑ x ∈ d.partners, c.entry a p x) + (∑ x ∈ d.partners, a.score (c.height p x)) =
      2*d.m*a.price + (∑ x ∈ d.partners, a.score (c.height x p)) :=
  c.entry_clean_basic a he ha.1 h

theorem entry_high (he : p ∈ highPoints S) (ha : a.Checks) (h : d.Valid S p)
    (ht : d.Traced S p) (hd : d ∈ c.runs p) :
    (∑ x ∈ d.partners, c.entry a p x) ≤ a.allowance :=
  c.entry_high_basic a he ha.2.2.1 h ht hd

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.ArrangementRuns.own_score
#print axioms Orchard.RealRows.ArrangementRuns.reverse_score
#print axioms Orchard.RealRows.ArrangementRuns.entry_high
