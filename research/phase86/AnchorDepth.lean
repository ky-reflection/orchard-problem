import research.phase86.AnchorLocal

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point}

def adjacents (X : Finset ℝ) (t : ℝ) := X.filter (Neighbors X t)

theorem adjacent_count (X : Finset ℝ) (t : ℝ) : (adjacents X t).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
  exact (third_neighbor (mem_filter.mp hx).2 (mem_filter.mp hy).2 xy
    (mem_filter.mp hz).2).elim xz.symm yz.symm

def thick (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) (h : ℕ) :=
  V.filter (Deep S V τ h)

def spill (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) :=
  S.biUnion fun p => (marks S V τ p).biUnion fun t =>
    (adjacents (columns S τ p) t).image (columnLine S τ p)

theorem spill_bound (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) :
    (spill S V τ).card ≤ 2 * (2*defects S + 6*(tripleLines S \ V).card) := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (mark_count S V τ))
  rw [mul_sum]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p _
  apply card_biUnion_le.trans
  have e := sum_le_sum (s := marks S V τ p)
    (fun t _ => (card_image_le (f := columnLine S τ p)).trans (adjacent_count (columns S τ p) t))
  simpa [mul_comm] using e

theorem miss_step (cut : Cut S τ) (V : Finset (Set Point)) (n : ℕ) :
    tripleLines S \ thick S V τ (n+1) ⊆
      (tripleLines S \ V) ∪ spill S (thick S V τ n) τ := by
  intro l hl
  obtain ⟨ht,nb⟩ := mem_sdiff.mp hl
  by_cases hv : l ∈ V
  · apply mem_union_right
    have ok : ¬∀ m, Linked S τ l m → Deep S V τ n m := by
      intro h
      exact nb (mem_filter.mpr ⟨hv,hv,h⟩)
    push Not at ok
    obtain ⟨m,⟨p,hp,q,hq,u,hu,el,em,adj⟩,bad⟩ := ok
    have nm : line p u ∉ thick S V τ n := by
      intro h
      rw [← em] at h
      exact bad (mem_filter.mp h).2
    have mk : slope τ p u ∈ marks S (thick S V τ n) τ p :=
      mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,nm⟩,rfl⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨_,mk,mem_image.mpr
      ⟨_,mem_filter.mpr ⟨adj.1,adj.symm⟩,(column_eq cut hp hq).trans el.symm⟩⟩⟩
  exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hv⟩)

theorem depth_budget (cut : Cut S τ) (V : Finset (Set Point)) (h : ℕ) :
    2*defects S + 6*(tripleLines S \ thick S V τ h).card ≤
      13^h * (2*defects S + 6*(tripleLines S \ V).card) := by
  induction h with
  | zero =>
    have e : thick S V τ 0 = V := filter_true_of_mem (fun _ hx => hx)
    rw [e,pow_zero,one_mul]
  | succ h ih =>
    have e := (card_le_card (miss_step cut V h)).trans (card_union_le _ _)
    have f := spill_bound S (thick S V τ h) τ
    have b : (tripleLines S \ V).card ≤ (tripleLines S \ thick S V τ h).card :=
      card_le_card (fun l hl => mem_sdiff.mpr ⟨(mem_sdiff.mp hl).1,fun m =>
        (mem_sdiff.mp hl).2 (mem_filter.mp m).1⟩)
    rw [pow_succ,mul_comm (13^h),mul_assoc]
    exact le_trans (by omega : _ ≤ 13*(2*defects S + 6*(tripleLines S \ thick S V τ h).card))
      (Nat.mul_le_mul_left 13 ih)

def price (h : ℕ) := apCost + 13^h

/-- All original AP columns with an individual local coordinate system.
No depth, balls, selected groups, mark counts or source loads are inputs. -/
theorem undilated_bound (D : Finset (Set Point)) (h : ℕ) (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (rooms : APGeoRoom.LocalRooms S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (localData : ∀ l ∈ D, AtLine S V τ A l) (sub : D ⊆ V) :
    D.card ≤ price h * (2*defects S + 6*(tripleLines S \ V).card) := by
  let W := thick S V τ h
  have one := local_bound (D ∩ W) h large cut good rooms through coh
    (fun l hl => localData l (mem_inter.mp hl).1)
    (fun _ hl => (mem_filter.mp (mem_inter.mp hl).2).2)
  have two : (D \ W).card ≤ (tripleLines S \ W).card :=
    card_le_card fun _ m => mem_sdiff.mpr
      ⟨good (sub (mem_sdiff.mp m).1),(mem_sdiff.mp m).2⟩
  have b := depth_budget cut V h
  unfold price
  rw [add_mul,← card_inter_add_card_sdiff D W]
  exact Nat.add_le_add one (two.trans ((by omega :
    (tripleLines S \ W).card ≤ 2*defects S + 6*(tripleLines S \ W).card).trans b))

#print axioms adjacent_count
#print axioms spill_bound
#print axioms miss_step
#print axioms depth_budget
#print axioms undilated_bound

end
end OrchardAudit86.Anchor
