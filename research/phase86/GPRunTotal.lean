import research.phase86.GPRunCover

/-! Global charge for nonlinear runs. Only the incidence paths for a fixed
    anchor use a subcover. The paid pairs themselves identify that anchor,
    so there is no factor for the number of original pivots. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

abbrev SlotsOf := Finset Point → Point → ℕ
def launch (S : Finset Point) (R : SlotsOf) (m L : ℕ) (X : Finset Point) :=
  starts S X (R X) m L

def bank (F : Finset (Finset Point)) (f : Finset Point → Finset Point) (u : ℕ) :=
  (F.filter (fun X => u ≤ (f X).card)).biUnion (fun X => (f X) ×ˢ (f X))

def owned (S : Finset Point) (B : Finset (Point × Point)) (z : Point) :=
  B.filter (fun p => Regular S z p.1 p.2)

variable {S X : Finset Point} {F : Finset (Finset Point)} {u m L A P M : ℕ}
variable {z : Point} {d : Run} {R : SlotsOf}

theorem bank_card (F : Finset (Finset Point)) (f : Finset Point → Finset Point) (u : ℕ) :
    (bank F f u).card ≤ tailMass F (fun X => (f X).card) u := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro X _
  rw [card_product,pow_two]

theorem owned_disjoint (S : Finset Point) (B : Finset (Point × Point)) :
    (∑ z ∈ S, (owned S B z).card) ≤ B.card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro p hp
    obtain ⟨_,_,hz⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hz).1
  intro z _ w _ hne
  apply disjoint_left.mpr
  intro p hp hp'
  have a : Regular S z p.1 p.2 := (mem_filter.mp hp).2
  have b : Regular S w p.1 p.2 := (mem_filter.mp hp').2
  exact hne (a.swap.swap_last.unique b.swap.swap_last)

theorem charge_one (hd : OnTrace S F u z d)
    (hf : ∀ X ∈ F, Support S X) (hs : ∀ X ∈ F, Slots X (R X))
    (hm : 1 ≤ m) (hl : 10000*m ≤ L) (hu : 5000*m ≤ u) :
    (firsts d).card ≤ 2*((owned S (bank F (launch S R m L) u) z).filter
      (fun p => p.1 ∈ firsts d)).card := by
  obtain ⟨hv,ht,hsize,X,hX,hsub⟩ := hd
  have hg := (hs X hX).good_pairs hv ht (hf X hX).sub hsub hm hl (by omega)
  let G := goodCols S X (R X) m L d
  have idx (i : ℕ) (hi : i ∈ G) : i < d.m := mem_range.mp (mem_filter.mp hi).1
  have inj : Set.InjOn d.q ↑G :=
    fun i hi j hj eq => of_not_not (fun h => hv.q_ne (idx i hi) (idx j hj) h eq)
  have hs' : G.card ≤ (launch S R m L X).card :=
    card_le_card_of_injOn d.q (fun _ h => (mem_filter.mp h).2.1) inj
  have hc : d.m ≤ 2*G.card := hg
  have rich : u ≤ (launch S R m L X).card := by omega
  apply (card_image_le.trans (card_range _).le).trans
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun i => (d.q i,d.r i))
  · intro i hi
    have hp := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hv.central i (idx i hi)⟩,
      mem_image_of_mem d.q hp.1⟩
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,rich⟩,mem_product.mpr hp.2⟩
  · intro i hi j hj he
    exact inj hi hj (congrArg Prod.fst he)

theorem row_bound (hspan : Dual.Spans S)
    (hf : ∀ X ∈ F, Support S X) (hs : ∀ X ∈ F, Slots X (R X))
    (hm : 1 ≤ m) (hl : 10000*m ≤ L) (hu : 5000*m ≤ u) (z : Point) :
    (row S F u z).card ≤ 4*(owned S (bank F (launch S R m L) u) z).card := by
  let B := owned S (bank F (launch S R m L) u) z
  let f := fun d => B.filter (fun p => p.1 ∈ firsts d)
  obtain ⟨W,hW,hc,hload⟩ := row_cover hspan F u z
  have hmass : ∑ d ∈ W, (f d).card ≤ 2*B.card := by
    rw [Rich.count_hits W B f (fun _ _ => filter_subset _ _)]
    have step (p : Point × Point) (_hp : p ∈ B) :
        (W.filter fun d => p ∈ f d).card ≤ 2 := by
      apply le_trans _ (hload p.1)
      apply card_le_card
      intro d hd
      obtain ⟨hd,hp'⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hd,(mem_filter.mp hp').2⟩
    simpa [mul_comm] using sum_le_sum step
  have hsum : ∑ d ∈ W, (firsts d).card ≤ ∑ d ∈ W, 2*(f d).card :=
    sum_le_sum (fun d hd => charge_one (hW d hd) hf hs hm hl hu)
  rw [← mul_sum] at hsum
  apply ((card_le_card hc).trans card_biUnion_le).trans
  change _ ≤ 4*B.card
  omega

theorem all_rows (hspan : Dual.Spans S)
    (hf : ∀ X ∈ F, Support S X) (hs : ∀ X ∈ F, Slots X (R X))
    (hm : 1 ≤ m) (hl : 10000*m ≤ L) (hu : 5000*m ≤ u) :
    ∑ z ∈ S, (row S F u z).card ≤ 4*tailMass F (fun X => (launch S R m L X).card) u := by
  apply le_trans (sum_le_sum (s := S) (fun z _ => row_bound hspan hf hs hm hl hu z))
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ ((owned_disjoint _ _).trans (bank_card _ _ _))

theorem nonlinear_rows {Q : Finset Point → Point → Finset Point}
    (hspan : Dual.Spans S) (hn : 1 ≤ S.card)
    (h : Packets S F (launch S R m L) Q A P) (hs : ∀ X ∈ F, Slots X (R X))
    (small : ∀ X ∈ F, X.card ≤ M)
    (hm : 1 ≤ m) (hl : 10000*m ≤ L) (hu : 5000*m ≤ u) :
    u * (∑ z ∈ S, (row S F u z).card) ≤ 32*arcK A P*(S.card*M*u + S.card^2) := by
  have hr (X : Finset Point) (hx : X ∈ F) : (launch S R m L X).card ≤ M :=
    (card_filter_le _ _).trans (small X hx)
  have h₁ := Nat.mul_le_mul_left u (all_rows hspan h.support hs hm hl hu)
  have h₂ := h.tail hn hr (by omega : 1 ≤ u)
  linarith only [h₁,h₂]

#print axioms bank_card
#print axioms owned_disjoint
#print axioms charge_one
#print axioms row_bound
#print axioms all_rows
#print axioms nonlinear_rows

end
end OrchardAudit86.GP.Arc
