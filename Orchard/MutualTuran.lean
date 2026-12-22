import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Turán's bound with an exceptional colour

In a triangle with two equally coloured endpoints the repeated
colour must be zero and the remaining colour two. This local
rule already excludes a four-clique.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Mutual

variable {α β : Type*} {L K : Finset α} {χ : α → ℤ} {R : α → α → Prop}
  {a b c d : α}

structure Rules (L : Finset α) (χ : α → ℤ) (R : α → α → Prop) : Prop where
  symm : ∀ {u v}, R u v → R v u
  loop : ∀ u ∈ L, ¬R u u
  colour : ∀ u ∈ L, 0 ≤ χ u ∧ χ u < 3
  tri : ∀ u ∈ L, ∀ v ∈ L, ∀ w ∈ L, R u v → R u w → R v w →
    χ u = χ v → χ u = 0 ∧ χ w = 2

namespace Rules

variable (h : Rules L χ R)
include h

theorem distinct (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hab : R a b) (hac : R a c) (had : R a d)
    (hbc : R b c) (hbd : R b d) (hcd : R c d) : χ a ≠ χ b := by
  intro he
  obtain ⟨_,hc'⟩ := h.tri _ ha _ hb _ hc hab hac hbc he
  obtain ⟨_,hd'⟩ := h.tri _ ha _ hb _ hd hab had hbd he
  have := (h.tri _ hc _ hd _ ha hcd (h.symm hac) (h.symm had) (hc'.trans hd'.symm)).1
  omega

theorem no_four (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hab : R a b) (hac : R a c) (had : R a d)
    (hbc : R b c) (hbd : R b d) (hcd : R c d) : False := by
  have := h.distinct ha hb hc hd hab hac had hbc hbd hcd
  have := h.distinct ha hc hb hd hac hab had (h.symm hbc) hcd hbd
  have := h.distinct ha hd hb hc had hab hac (h.symm hbd) (h.symm hcd) hbc
  have := h.distinct hb hc ha hd hbc (h.symm hab) hbd (h.symm hac) hcd had
  have := h.distinct hb hd ha hc hbd (h.symm hab) hbc (h.symm had) (h.symm hcd) hac
  have := h.distinct hc hd ha hb hcd (h.symm hac) (h.symm hbc) (h.symm had) (h.symm hbd) hab
  have := h.colour _ ha
  have := h.colour _ hb
  have := h.colour _ hc
  have := h.colour _ hd
  omega

theorem turan (hk : K ⊆ L) (user : α → β) (E : Finset (β × β))
    (he : ∀ z ∈ E, ∃ u ∈ K, ∃ v ∈ K, user u = z.1 ∧ user v = z.2 ∧ R u v) :
    3*E.card ≤ 2*K.card*K.card := by
  let H : SimpleGraph K :=
    { Adj := fun u v => R u.val v.val
      symm := ⟨fun _ _ => h.symm⟩
      loopless := ⟨fun u => h.loop _ (hk u.property)⟩ }
  have cf : H.CliqueFree (3+1) := by
    intro t ht
    obtain ⟨hm,ht⟩ := (H.isNClique_iff).mp ht
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp ht
    have ha : a ∈ (↑({a,b,c,d} : Finset K) : Set K) := by simp
    have hb : b ∈ (↑({a,b,c,d} : Finset K) : Set K) := by simp
    have hc : c ∈ (↑({a,b,c,d} : Finset K) : Set K) := by simp
    have hd : d ∈ (↑({a,b,c,d} : Finset K) : Set K) := by simp
    exact h.no_four (hk a.property) (hk b.property) (hk c.property) (hk d.property)
      (hm ha hb hab) (hm ha hc hac) (hm ha hd had) (hm hb hc hbc) (hm hb hd hbd) (hm hc hd hcd)
  let f (t : H.Dart) := (user t.fst.val,user t.snd.val)
  have he' : E ⊆ univ.image f := by
    intro z hz
    obtain ⟨u,hu,v,hv,hu',hv',hr⟩ := he z hz
    exact mem_image.mpr ⟨⟨(⟨u,hu⟩,⟨v,hv⟩),hr⟩,mem_univ _,Prod.ext hu' hv'⟩
  have hu := (card_le_card he').trans card_image_le
  rw [card_univ,H.dart_card_eq_twice_card_edges] at hu
  have hf := cf.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_three,Fintype.card_coe,sq] at hf
  rw [mul_assoc]
  omega

end Rules
end Orchard.Mutual

#print axioms Orchard.Mutual.Rules.no_four
#print axioms Orchard.Mutual.Rules.turan
