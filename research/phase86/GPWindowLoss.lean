import research.phase86.GPWindowBuild

namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

def missed (R : Point → ℕ) (X : Finset Point) (right : Bool) (z : Point)
    (l r : ℝ) (D : Finset ℝ) (m L : ℕ) :=
  X.filter (fun p => inSlice right z l r p ∧ ¬∃ T, Block R X p z D m L T)

variable {X : Finset Point} {R : Point → ℕ}

theorem Slots.one_loss (h : Slots X R) (right : Bool) (z : Point)
    (l r : ℝ) (D : Finset ℝ) (m L : ℕ) (hm : 1 ≤ m)
    (hd : ∀ p ∈ X, inSlice right z l r p → radial z p ∈ D) (k : ℕ) :
    ((missed R X right z l r D m L).filter fun p => R p = k).card * L ≤
      m*(66*L+32*D.card) := by
  let U := X.filter fun p => R p = k
  let W := (missed R X right z l r D m L).filter fun p => R p = k
  have sub : W ⊆ U := by
    intro x hx
    obtain ⟨hx,hk⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hk⟩
  by_cases hu : U.Nonempty
  · obtain ⟨q,hin,hs,ho,ht⟩ := (h.sectionAt k).samples
    have hpos := card_pos.mpr hu
    let N := U.card-1
    have hc : N+1 = U.card := by unfold N; omega
    have hi (i : ℕ) (he : i < N+1) : q i ∈ X ∧ R (q i) = k :=
      mem_filter.mp (hin i (he.trans_eq hc))
    have hr (p : Point) (hp : p ∈ X) (he : R p = k) : ∃ i < N+1, q i = p := by
      rw [hc]
      exact hs p (mem_filter.mpr ⟨hp,he⟩)
    have ord (i j : ℕ) (e : i < j) (e' : j < N+1) :=
      ho i j e (e'.trans_eq hc)
    let d := expense q N L right z l r D
    let B := (range (N+1)).filter fun i => L ≤ ∑ j ∈ part (N+1) m i, d j
    have cov : W ⊆ B.image q := by
      intro p hp
      obtain ⟨u,hu⟩ := mem_filter.mp hp
      obtain ⟨hx,hp',hn⟩ := mem_filter.mp u
      obtain ⟨i,hi',rfl⟩ := hr p hx hu
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',?_⟩,rfl⟩
      exact le_of_not_gt (fun cheap => hn
        (block_of_cheap hm (Nat.le_of_lt_succ hi') hi hr ord hd hp' cheap))
    have mass : B.card*L ≤ ∑ i ∈ B, ∑ j ∈ part (N+1) m i, d j := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    have htrack : Track q N := ht N (hc ▸ Nat.lt_succ_self N)
    apply (Nat.mul_le_mul_right L ((card_le_card cov).trans card_image_le)).trans
    apply mass.trans
    apply (sum_le_sum_of_subset (filter_subset _ _)).trans
    exact (slide (N+1) m d).trans (Nat.mul_le_mul_left _ (htrack.expense_bound right z l r D L))
  · have he : W.card = 0 := Nat.eq_zero_of_le_zero ((card_le_card sub).trans
      (by rw [not_nonempty_iff_eq_empty.mp hu,card_empty]))
    change W.card * L ≤ _
    rw [he,zero_mul]; exact Nat.zero_le _

theorem Slots.loss (h : Slots X R) (right : Bool) (z : Point)
    (l r : ℝ) (D : Finset ℝ) (m L : ℕ) (hm : 1 ≤ m)
    (hd : ∀ p ∈ X, inSlice right z l r p → radial z p ∈ D) :
    (missed R X right z l r D m L).card * L ≤ 3*m*(66*L+32*D.card) := by
  have hs : ∀ p ∈ missed R X right z l r D m L, R p ∈ range 3 :=
    fun p hp => mem_range.mpr (h.few p (mem_filter.mp hp).1)
  have e := sum_fiberwise_of_maps_to hs (fun _ => L)
  rw [sum_const,smul_eq_mul] at e
  rw [← e]
  have hb := sum_le_sum (s := range 3) (fun k _ => h.one_loss right z l r D m L hm hd k)
  simpa only [sum_const,smul_eq_mul,card_range,mul_assoc] using hb

#print axioms Slots.one_loss
#print axioms Slots.loss
end
end OrchardAudit86.GP.Arc
