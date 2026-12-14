import Orchard.SideCredit

/-!
# Regular sectors on the two rays of a triple intersection

Two given supports can bound at most four sectors on the antipodal
lift. The sectors may be nontriangular. The only data needed for
the count are a side sign and a choice of vertex ray.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x r : Point} {l : Set Point}

def Touches (S A : Finset Point) (l : Set Point) : Prop :=
  ∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ l

def regularSectors (S : Finset Point) (r : Point) (l : Set Point) :=
  (chambers S).filter fun A => Touches S A l ∧
    ∀ p ∈ pointsOn S l, p ≠ r → p ∈ sides S A

def tripleBase (S : Finset Point) (r : Point) (l : Set Point) :=
  (baseFees S r l).filter fun A => ¬ Good S A ∧
    ∃ p ∈ sides S A, p ∈ l ∧ p ≠ r ∧ ¬ Tri S (flip A p)

theorem Tri.touches (h : Tri S A) (hp : p ∈ sides S A) (hx : x ∈ sides S A) (hn : p ≠ x) :
    Touches S A (line p x) := by
  rcases h.vertex hp hx hn with h|h
  · exact ⟨_,h,fun _ => cross_zero⟩
  · exact ⟨_,h,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩

theorem Touches.flip (h : Touches S A l) (hp : p ∈ l) : Touches S (Dual.flip A p) l := by
  obtain ⟨v,hv,hz⟩ := h
  exact ⟨v,hv.flip ((hz p).mpr hp),hz⟩

theorem Touches.antipode (h : Touches S A l) : Touches S (S \ A) l := by
  obtain ⟨v,hv,hz⟩ := h
  exact ⟨opposite v,hv.antipode,fun t => by rw [val_opposite,neg_eq_zero,hz]⟩

theorem Touches.ray (h : Touches S A (line p x)) (hs : Spans S) (hne : p ≠ x) :
    Weak S A (cross p x) ∨ Weak S A (opposite (cross p x)) := by
  obtain ⟨v,hv,hz⟩ := h
  obtain ⟨q,hq⟩ : ∃ q, q ∉ line p x := by
    by_contra! hh
    obtain ⟨a,_,b,_,c,_,hab,hout⟩ := hs
    exact hout (line_unique ⟨p,x,hne,rfl⟩ (hh a) (hh b) hab ▸ hh c)
  exact oriented_ray hv ((hz _).mpr (left_mem_line p x)) ((hz _).mpr (right_mem_line p x))
    hne (mt (hz q).mp hq)

theorem named_triple (hl : l ∈ tripleLines S) (hr : r ∈ pointsOn S l) :
    ∃ p x, Regular S p x r ∧ line p x = l := by
  obtain ⟨hi,hc⟩ := mem_tripleLines.mp hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((pointsOn S l).erase r).card by
    rw [card_erase_of_mem hr,hc]; decide)
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hm,hp⟩ := mem_pointsOn.mp hp
  obtain ⟨hn,hr⟩ := mem_pointsOn.mp hr
  have he := line_unique hi hp hr hne
  obtain ⟨x,hx⟩ := Regular.third hm hn hne (he ▸ hc)
  exact ⟨p,x,hx.swap_last,(line_unique hi hp (he.symm ▸ (show x ∈ line p r from hx.col)) hx.pr).symm⟩

theorem regular_sector (hr : Regular S p x r) (ha : A ∈ chambers S)
    (hp : p ∈ sides S A) (hx : x ∈ sides S A) (ht : Touches S A (line p x)) :
    A ∈ regularSectors S r (line p x) := by
  refine mem_filter.mpr ⟨ha,ht,?_⟩
  intro t hm hn
  obtain ⟨hs,hl⟩ := mem_pointsOn.mp hm
  rcases (hr.mem_iff hs).mp hl with rfl|rfl|h
  exacts [hp,hx,(hn h).elim]

theorem tripleBase_sector (ha : A ∈ tripleBase S r l) : A ∈ regularSectors S r l := by
  obtain ⟨hm,_,_⟩ := mem_filter.mp ha
  obtain ⟨hm,_⟩ := mem_filter.mp hm
  obtain ⟨hc,ht,p,x,hp,hx,hr,rfl⟩ := mem_filter.mp hm
  exact regular_sector hr hc hp hx (ht.touches hp hx hr.pq)

theorem regularSectors_le (hs : Spans S) (hl : l ∈ tripleLines S) (hr : r ∈ pointsOn S l) :
    (regularSectors S r l).card ≤ 4 := by
  obtain ⟨p,x,ht,rfl⟩ := named_triple hl hr
  let f := fun A : Finset Point => (decide (p ∈ A),decide (Weak S A (cross p x)))
  have hi : Set.InjOn f ↑(regularSectors S r (line p x)) := by
    intro A ha B hb he
    have he' : (p ∈ A ↔ p ∈ B) ∧ (Weak S A (cross p x) ↔ Weak S B (cross p x)) := by
      simpa only [f,Prod.mk.injEq,decide_eq_decide] using he
    obtain ⟨hA,hv,hsA⟩ := mem_filter.mp ha
    obtain ⟨hB,hw,hsB⟩ := mem_filter.mp hb
    have mp : p ∈ pointsOn S (line p x) := mem_pointsOn.mpr ⟨ht.p_mem,left_mem_line _ _⟩
    have mx : x ∈ pointsOn S (line p x) := mem_pointsOn.mpr ⟨ht.q_mem,right_mem_line _ _⟩
    have h₁ := wall_sign hA hB (hsA x mx ht.qr) (hsB x mx ht.qr)
      ht.p_mem ht.pq.symm he'.1 ht.r_mem ht.qr.symm ht.swap.col
    have h₂ := wall_sign hA hB (hsA p mp ht.pr) (hsB p mp ht.pr)
      ht.r_mem ht.pr h₁ ht.q_mem ht.pq.symm ht.swap_last.col
    ext t
    by_cases hm : t ∈ S
    · by_cases ho : t ∈ line p x
      · rcases (ht.mem_iff hm).mp ho with rfl|rfl|rfl
        exacts [he'.1,h₂,h₁]
      have hn : val t (cross p x) ≠ 0 := mt cross_zero.mp ho
      by_cases hu : Weak S A (cross p x)
      · exact (hu.sign hm hn).trans ((he'.2.mp hu).sign hm hn).symm
      have hn' : val t (opposite (cross p x)) ≠ 0 := by rwa [val_opposite,neg_ne_zero]
      exact (((hv.ray hs ht.pq).resolve_left hu).sign hm hn').trans
        (((hw.ray hs ht.pq).resolve_left (mt he'.2.mpr hu)).sign hm hn').symm
    exact iff_of_false (fun h => hm ((mem_chambers.mp hA).1 h))
      (fun h => hm ((mem_chambers.mp hB).1 h))
  have hc : (regularSectors S r (line p x)).card ≤ (univ : Finset (Bool × Bool)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rwa [show (univ : Finset (Bool × Bool)).card = 4 by decide] at hc

end Orchard.Dual

#print axioms Orchard.Dual.named_triple
#print axioms Orchard.Dual.tripleBase_sector
#print axioms Orchard.Dual.regularSectors_le
