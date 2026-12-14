import Orchard.ConicFactors
import Orchard.StripPaths

/-!
# Lines and pairs of conics

A line-free quadratic meets a line in at most two points. For two such
quadratics with two common points, first match the quadratic terms on
their joining line. The difference vanishes on that entire line. If
it is nonzero then two lines cover its zeros, giving at most four common
points. Only a witness distinguishing the two zero sets is required.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows.Quad

variable {P Q : Quad} {p q r : Point} {l : Set Point} {A S : Finset Point}

def leading (Q : Quad) (p q : Point) :=
  Q.c20*(q.1-p.1)^2 + Q.c11*(q.1-p.1)*(q.2-p.2) + Q.c02*(q.2-p.2)^2

theorem restrict (Q : Quad) (p q : Point) (t : ℝ) :
    Q.value (along p q t).1 (along p q t).2 =
      (1-t)*Q.value p.1 p.2 + t*Q.value q.1 q.2 + t*(t-1)*Q.leading p q := by
  dsimp only [along,value,leading]
  ring1

private theorem direction_ne (hpq : p ≠ q) : q.1-p.1 ≠ 0 ∨ q.2-p.2 ≠ 0 := by
  by_cases hx : q.1-p.1 = 0
  · exact Or.inr fun hy => hpq (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
  · exact Or.inl hx

theorem LineFree.leading_ne (h : Q.LineFree) (hp : Q.On p) (hq : Q.On q) (hpq : p ≠ q) :
    Q.leading p q ≠ 0 := by
  obtain ⟨t,ht⟩ := h p.1 p.2 _ _ (direction_ne hpq)
  intro he
  apply ht
  change Q.value (along p q t).1 (along p q t).2 = 0
  rw [restrict,hp,hq,he]
  ring1

theorem LineFree.no_three (h : Q.LineFree) (hp : Q.On p) (hq : Q.On q) (hr : Q.On r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hc : Collinear p q r) : False := by
  obtain ⟨t,rfl⟩ := exists_param hpq hc
  have ht : t ≠ 0 := fun he => hpr (he ▸ (along_zero p q).symm)
  have ht' : t-1 ≠ 0 := fun he => hqr ((sub_eq_zero.mp he) ▸ (along_one p q).symm)
  rw [On,restrict,hp,hq,mul_zero,mul_zero,zero_add,zero_add] at hr
  exact mul_ne_zero (mul_ne_zero ht ht') (h.leading_ne hp hq hpq) hr

theorem LineFree.regular (h : Q.LineFree) (ht : Regular S p q r)
    (hp : Q.On p) (hq : Q.On q) : ¬ Q.On r :=
  fun hr => h.no_three hp hq hr ht.pq ht.pr ht.qr ht.col

theorem LineFree.line_le_two (h : Q.LineFree) (hl : IsLine l) (ha : ∀ p ∈ A, Q.On p)
    (hm : ∀ p ∈ A, p ∈ l) : A.card ≤ 2 := by
  by_cases hd : 1 < A.card
  · obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hd
    have hs : A ⊆ {p,q} := by
      intro r hr
      by_cases hpr : p = r
      · simp [hpr]
      by_cases hqr : q = r
      · simp [hqr]
      have he := line_unique hl (hm p hp) (hm q hq) hne
      exact (h.no_three (ha _ hp) (ha _ hq) (ha _ hr) hne hpr hqr
        (show r ∈ line p q by rw [← he]; exact hm _ hr)).elim
    exact (Finset.card_le_card hs).trans (by simp [hne])
  · omega

theorem LineFree.two_lines (h : Q.LineFree) {m : Set Point} (hl : IsLine l) (hm : IsLine m)
    (ha : ∀ p ∈ A, Q.On p) (hu : ∀ p ∈ A, p ∈ l ∨ p ∈ m) : A.card ≤ 4 := by
  have he := Finset.card_filter_add_card_filter_not (s := A) (fun p => p ∈ l)
  have h₁ := h.line_le_two (A := A.filter (· ∈ l)) hl
    (fun p hp => ha p (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have h₂ := h.line_le_two (A := A.filter (· ∉ l)) hm
    (fun p hp => ha p (Finset.mem_filter.mp hp).1)
    (fun p hp => (hu p (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2)
  omega

def difference (P Q : Quad) (c : ℝ) : Quad :=
  ⟨P.c20-c*Q.c20,P.c11-c*Q.c11,P.c02-c*Q.c02,
   P.c10-c*Q.c10,P.c01-c*Q.c01,P.c00-c*Q.c00⟩

theorem difference_value (P Q : Quad) (c x y : ℝ) :
    (difference P Q c).value x y = P.value x y - c*Q.value x y := by
  dsimp only [difference,value]
  ring1

theorem LineFree.common_le_four (h : Q.LineFree) (h' : P.LineFree)
    (hd : ∃ p, ¬ (P.On p ↔ Q.On p)) (ha : ∀ p ∈ A, Q.On p ∧ P.On p) : A.card ≤ 4 := by
  by_cases hn : 1 < A.card
  · obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hn
    obtain ⟨hp₁,hp₂⟩ := ha p hp
    obtain ⟨hq₁,hq₂⟩ := ha q hq
    let c := P.leading p q / Q.leading p q
    have hu := h.leading_ne hp₁ hq₁ hpq
    have hc : c ≠ 0 := div_ne_zero (h'.leading_ne hp₂ hq₂ hpq) hu
    have hd' : (difference P Q c).Nonzero := by
      obtain ⟨z,hz⟩ := hd
      refine ⟨z.1,z.2,?_⟩
      rw [difference_value]
      intro he
      apply hz
      rw [On,On,sub_eq_zero.mp he,mul_eq_zero_iff_left hc]
    have hline : ¬ (difference P Q c).LineFree := by
      intro hf
      obtain ⟨t,ht⟩ := hf p.1 p.2 _ _ (direction_ne hpq)
      apply ht
      change (difference P Q c).value (along p q t).1 (along p q t).2 = 0
      rw [difference_value,restrict,restrict,hp₁,hp₂,hq₁,hq₂]
      have hv : c * Q.leading p q = P.leading p q := div_mul_cancel₀ _ hu
      linear_combination -(t*(t-1)) * hv
    obtain ⟨l,m,hl,hm,hz⟩ := split hd' hline
    apply h.two_lines hl hm (fun x hx => (ha x hx).1)
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := ha x hx
    exact hz x (by rw [On,difference_value,hx₁,hx₂,mul_zero,sub_zero])
  · omega

theorem LineFree.line_and_conic (h : Q.LineFree) (h' : P.LineFree) (hl : IsLine l)
    (hd : ∃ p, ¬ (P.On p ↔ Q.On p)) (ha : ∀ p ∈ A, Q.On p)
    (hu : ∀ p ∈ A, p ∈ l ∨ P.On p) : A.card ≤ 6 := by
  have he := Finset.card_filter_add_card_filter_not (s := A) (fun p => p ∈ l)
  have h₁ := h.line_le_two (A := A.filter (· ∈ l)) hl
    (fun p hp => ha p (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have h₂ := h.common_le_four (A := A.filter (· ∉ l)) h' hd (by
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    exact ⟨ha p hm,(hu p hm).resolve_left hn⟩)
  omega

end Orchard.RealRows.Quad

#print axioms Orchard.RealRows.Quad.LineFree.no_three
#print axioms Orchard.RealRows.Quad.LineFree.common_le_four
#print axioms Orchard.RealRows.Quad.LineFree.line_and_conic
