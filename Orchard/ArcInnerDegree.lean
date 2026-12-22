import Orchard.ArcInnerSuccess

/-!
# Full-degree requirements away from the two endpoint fibres

For each omitted point the common label and an entire endpoint
fibre admit no completion on the arc. With a remaining intermediate
point, endpoint partners can complete only outside or in that same
intermediate block. The parity charges apply to the full degrees.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ x : G} {A I O X Y T L : Finset G}
  {w : OrchardFibre.Frame} {k : ℕ} {D : Finset (G × G)}
  {degree : G → ℤ} {q : ℤ}

theorem arcForbidden.join (h : arcForbidden κ x X I) (h' : arcForbidden κ x Y I) :
    arcForbidden κ x (X ∪ Y) I := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact h y hy
  exact h' y hy

namespace ArcInner

variable (p : ArcInner κ A I O X Y T L)
include p

theorem hidden (hx : x ∈ O) :
    ∃ Z ⊆ I, X.card+T.card ≤ Z.card ∧ arcForbidden κ x Z I := by
  rcases p.exclusive _ hx with hn|hn
  · refine ⟨X ∪ T,union_subset (subset_union_left.trans p.left) p.right,?_,
      hn.join (p.outside_t _ hx)⟩
    rw [card_union_of_disjoint (p.named.mono_left subset_union_left)]
  refine ⟨Y ∪ T,union_subset (subset_union_right.trans p.left) p.right,?_,
    hn.join (p.outside_t _ hx)⟩
  rw [card_union_of_disjoint (p.named.mono_left subset_union_right)]
  exact Nat.add_le_add_right p.ordered _

variable (hb : ArcBudget w κ A k D degree)
include hb

theorem outside_degree (hx : x ∈ O) :
    max 0 ((X.card:ℤ)+T.card-O.card-w.k) ≤ degree x := by
  obtain ⟨Z,hz,hle,hn⟩ := p.hidden hx
  have hz' : x ∉ Z := fun hm => disjoint_left.mp p.apart (hz hm) hx
  have ht := hb.box_degree (p.outer hx) (hz.trans p.sub) hz'
  have hs : arcN κ {x} Z A ≤ arcN κ {x} Z O := by
    apply arcN_restrict
    intro u hu y hy z hm he
    refine ⟨hu,hy,?_⟩
    rcases p.left_or_right hm with hi|ho
    · exact False.elim (hn _ hy _ hi (by rw [← mem_singleton.mp hu,← he]; abel))
    exact ho
  have hh := hs.trans ((arcN_flip κ {x} Z O).le.trans (arcN_bound κ {x} O Z))
  rw [card_singleton,Nat.cast_one,one_mul] at hh
  have := hb.internal _ (p.outer hx)
  omega

theorem intermediate_degree (hx : x ∈ L) :
    max 0 ((X.card:ℤ)+Y.card-O.card-L.card-w.k) ≤ degree x := by
  have hx' := p.sub (p.other hx)
  have hn : x ∉ X ∪ Y := fun hm => disjoint_left.mp p.xrest hm hx
  have ht := hb.box_degree hx' (p.left.trans p.sub) hn
  have hs : arcN κ {x} (X ∪ Y) A ≤ arcN κ {x} (X ∪ Y) (L ∪ O) := by
    apply arcN_restrict
    intro u hu y hy z hm he
    refine ⟨hu,hy,?_⟩
    rcases p.left_or_right hm with hi|ho
    · exact mem_union_left _ (p.intermediate hy hx hi (by rw [← mem_singleton.mp hu,add_comm y u,he]))
    exact mem_union_right _ ho
  have hh := hs.trans ((arcN_flip κ {x} (X ∪ Y) (L ∪ O)).le.trans (arcN_bound κ {x} (L ∪ O) _))
  rw [card_singleton,Nat.cast_one,one_mul,card_union_of_disjoint p.lout,Nat.cast_add] at hh
  rw [card_union_of_disjoint p.separate,Nat.cast_add] at ht
  have := hb.internal _ hx'
  omega

theorem interior_test (ho : ∀ x ∈ O, w.z q ≤ degree x) :
    w.interior O.card q X.card Y.card T.card ≤ w.G := by
  have he := hb.box_rows (p.left.trans p.sub)
  rw [card_union_of_disjoint p.separate,Nat.cast_add] at he
  have ht := sum_le_sum (s := T) fun _ hx => hb.mandatory (p.sub (p.right hx))
  rw [sum_const,nsmul_eq_mul] at ht
  have hl := hb.box_minimum (p.other.trans p.sub) (fun _ hx => p.intermediate_degree hb hx)
  have hs := hb.box_minimum p.outer (fun _ hx => max_le (ho _ hx) (p.outside_degree hb hx))
  have hd := hb.total
  rw [← p.add_sum] at hd
  have hc := p.add_card
  rw [card_union_of_disjoint p.separate,Nat.cast_add,hb.size] at hc
  have hh : w.m-O.card-X.card-Y.card-T.card = (L.card:ℤ) := by omega
  unfold OrchardFibre.Frame.interior
  dsimp only
  rw [hh]
  linarith only [p.successes,he,ht,hl,hs,hd]

end ArcInner
end Orchard

#print axioms Orchard.ArcInner.hidden
#print axioms Orchard.ArcInner.outside_degree
#print axioms Orchard.ArcInner.intermediate_degree
#print axioms Orchard.ArcInner.interior_test
