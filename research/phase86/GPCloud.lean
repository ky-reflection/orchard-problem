import research.phase86.GPReady

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC Weave
open scoped Classical
noncomputable section

variable {S : Finset Point} {u h : ℕ} {p q : Point}

/-- A directed window visits at most linearly many possible midpoints.
    The subcover is taken on the actual paths through the chosen label. -/
def cloud (S : Finset Point) (p : Point) (h : ℕ) (y : Point) :=
  S.filter fun x => ∃ D : Arm S p x (h+1), ∃ i, Within h i ∧ D.Q i = y

def bridgePath (D : Arm S p q (h+1)) (j : ℕ) := D.Q ((j:ℤ)-h)

theorem bridge_simple (D : Arm S p q (h+1)) :
    SimplePath (alongRun S p) (2*h+1) (bridgePath D) where
  step i hi := by
    let j := (i:ℤ)-h
    have hj : Within (h+1) j := by unfold j; omega
    have hk : Within (h+1) (j+1) := by unfold j; omega
    have he : bridgePath D (i+1) = D.Q (j+1) :=
      congrArg D.Q (by unfold j; omega)
    rw [he]
    exact ⟨D.distinct hj hk (by omega),D.R j,D.R (j+1),
      D.reg hj,D.reg hk,(D.diagonal hj hk).2.2.2,(D.diagonal hj hk).2.2.1⟩
  inj i j hi hj he :=
    D.distinct (i := (i:ℤ)-h) (k := (j:ℤ)-h) (by omega) (by omega) (by omega)

theorem cloud_card (hs : Dual.Spans S) (p y : Point) (h : ℕ) :
    (cloud S p h y).card ≤ 2*(2*h+1) := by
  let U := cloud S p h y
  let N := 2*h+1
  have rep (x : Point) (hx : x ∈ U) :
      ∃ f : ℕ → Point, SimplePath (alongRun S p) N f ∧
        x ∈ (range N).image f ∧ y ∈ (range N).image f := by
    obtain ⟨_,D,i,hi,eq⟩ := mem_filter.mp hx
    refine ⟨bridgePath D,bridge_simple D,mem_image.mpr ⟨h,mem_range.mpr (by unfold N;omega),?_⟩,
      mem_image.mpr ⟨(i+h).toNat,mem_range.mpr (by unfold N;omega),?_⟩⟩
    · exact (congrArg D.Q (sub_self (h:ℤ))).trans D.pivot
    · exact (congrArg D.Q (by omega : ((((i+h).toNat:ℕ):ℤ)-h)=i)).trans eq
  choose! f hf hx hy using rep
  obtain ⟨W,sub,eq,load⟩ := minimal_path_subcover (Adj := alongRun S p)
    (fun _ _ => along_symm) (fun _ _ _ _ => along_degree hs) U (fun _ => N) f hf
  have hW : W.card ≤ 2 := by
    apply le_trans _ (load y)
    apply card_le_card
    intro x h
    simp only [mem_filter,mem_image]
    exact ⟨h,mem_image.mp (hy x (sub h))⟩
  have cov : U ⊆ W.biUnion (fun x => (range N).image (f x)) := by
    intro x hm
    have e := Finset.ext_iff.mp eq x
    simp only [mem_biUnion,mem_image] at e ⊢
    obtain ⟨j,hj,he⟩ := mem_image.mp (hx x hm)
    exact e.mpr ⟨x,hm,j,hj,he⟩
  apply ((card_le_card cov).trans card_biUnion_le).trans
  apply le_trans (sum_le_sum (fun x (_ : x ∈ W) => card_image_le (s := range N) (f := f x)))
  rw [sum_const,smul_eq_mul,card_range]
  exact Nat.mul_le_mul_right _ hW

def trouble (S : Finset Point) (u h : ℕ) (p : Point) :=
  S.filter fun q => p ≠ q ∧ ¬Ready S u h p q

theorem trouble_row (hs : Dual.Spans S) (u h : ℕ) (p : Point) :
    (trouble S u h p).card ≤ (S.filter (Bad S u h p)).card +
      (4*(2*h+1))*(S.filter (fun y => Bad S u h y p)).card := by
  let Y := S.filter (fun y => Bad S u h y p)
  let Z := S.filter (fun x => ∃ y ∈ Y, Regular S p x y)
  have hz : Z.card ≤ Y.card := mate_bound (S := S) p (fun _ hx => (mem_filter.mp hx).2)
  have sub : trouble S u h p ⊆ S.filter (Bad S u h p) ∪ (Y ∪ Z).biUnion (cloud S p h) := by
    intro q hq
    obtain ⟨hq,hne,hnot⟩ := mem_filter.mp hq
    by_cases hb : Bad S u h p q
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hb⟩)
    apply mem_union_right
    have ex : ∃ D : Arm S p q (h+1), 2*u ≤ D.d.m ∧ Clear S D.d :=
      of_not_not (fun he => hb ⟨hne,he⟩)
    obtain ⟨D,hsize,clear⟩ := ex
    by_contra hd
    apply hnot
    refine ⟨D,hsize,clear,?_⟩
    intro i hi a ha
    have hreg := D.reg (i := i) (by unfold Within at *; omega)
    have hn : D.Q i ∉ Y ∪ Z := by
      intro hm
      exact hd (mem_biUnion.mpr ⟨D.Q i,hm,mem_filter.mpr ⟨hq,D,i,hi,rfl⟩⟩)
    have h₁ : a ∈ S ∧ a ≠ p ∧ a ∉ Y := by
      rcases mem_insert.mp ha with e|e
      · subst a
        exact ⟨hreg.q_mem,hreg.pq.symm,fun t => hn (mem_union_left _ t)⟩
      · have e' := mem_singleton.mp e
        subst a
        exact ⟨hreg.r_mem,hreg.pr.symm,fun t => hn (mem_union_right _
          (mem_filter.mpr ⟨hreg.q_mem,_,t,hreg⟩))⟩
    have ex' : ∃ W : Arm S a p (h+1), 2*u ≤ W.d.m ∧ Clear S W.d :=
      of_not_not (fun he => h₁.2.2 (mem_filter.mpr ⟨h₁.1,h₁.2.1,he⟩))
    obtain ⟨W,hl,hc⟩ := ex'
    exact ⟨⟨W.d,W.j,W.inside,le_trans (Nat.le_succ _) W.left,
      by have := W.right;omega⟩,hl,hc⟩
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (fun y (_ : y ∈ Y ∪ Z) => cloud_card hs p y h))
  rw [sum_const,smul_eq_mul]
  change _ ≤ _ * Y.card
  have hh := (card_union_le Y Z).trans (Nat.add_le_add_left hz _)
  apply (Nat.mul_le_mul_right _ hh).trans
  exact le_of_eq (by ring)

#print axioms bridge_simple
#print axioms cloud_card
#print axioms trouble_row
end
end OrchardAudit86.GP.Arc
