import Orchard.RefinedGate
import Orchard.SweepRun

/-!
# Why the intermediate triangle is good

A triangle with good neighbours across two distinct sides is good.
The intervening triangle of a row has the two consecutive central
chambers as such neighbours, once a turn across it is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular Run System partition_runs gapCost)

variable {S : Finset Point} {p : Point} {m : ℕ} {q r : ℕ → Point} {A : ℕ → Finset Point}

theorem Tri.between_good {B : Finset Point} {x y : Point} (ht : Tri S B)
    (hx : x ∈ sides S B) (hy : y ∈ sides S B) (hxy : x ≠ y)
    (hg : Good S (flip B x)) (hg' : Good S (flip B y)) : Good S B := by
  refine ⟨ht,?_⟩
  intro a ha b hb hab
  by_cases h₁ : a = x
  · subst a
    exact ht.adjacent_regular hx hb hab hg
  by_cases h₂ : a = y
  · subst a
    exact ht.adjacent_regular hy hb hab hg'
  rw [line_unique (l := line a b) ⟨a,b,hab,rfl⟩ (right_mem_line _ _) (left_mem_line _ _) hab.symm]
  by_cases h₃ : b = x
  · subst b
    exact ht.adjacent_regular hx ha hab.symm hg
  by_cases h₄ : b = y
  · subst b
    exact ht.adjacent_regular hy ha hab.symm hg'
  exact (hab (ht.unique hx hy hxy ha h₁ h₂ hb h₃ h₄)).elim

namespace Row

theorem between_good (h : Row S m p q r A 0) {i : ℕ} (hi : i+2 < m)
    (ht : Tri S (between A q i)) : Good S (between A q i) := by
  have f := h.face i (by omega)
  have hr := h.central (i+1) (by omega)
  unfold between at ht ⊢
  refine ht.between_good (flip_side f.third) (f.tri.rotate f.third f.first hr.swap) hr.qr ?_ ?_
  · rw [flip_flip]
    exact (h.patch i (by omega)).good
  · rw [← h.step i hi]
    exact (h.patch (i+1) hi).good

theorem valid_end (h : Row S m p q r A 0) (hs : Spans S) (hm : 5 ≤ m)
    (hd : ∀ i j, i < m → j < m → i ≠ j → line p (q i) ≠ line p (q j))
    (hflip : ∀ i, i+1 < m → Good S (flip (A i) p))
    (hg : ∀ i, i+2 < m → RefinedGate S (A i) p (line p (q (i+1)))) :
    ∃ u v, (Run.mk m q r u v).Valid S p := by
  have hR := h.reverse_at hs hflip
  have ht (i : ℕ) (hi : i+2 < m) : Tri S (between A q i) := by
    have f := h.face i (by omega)
    exact (hg i hi).2.2.1 _ f.third f.pr.symm (right_mem_line _ _)
  obtain ⟨u,hu⟩ := h.fixed_at hs (by omega) ht
  obtain ⟨v,hv⟩ := hR.fixed_at hs (by omega) (by
    intro i hi
    have f := hR.face i (by omega)
    exact (hg i hi).2.2.2.1 _ f.third f.pr.symm (h.central (i+1) (by omega)).col)
  let C := fun i => flip (between A q i) u
  have hC (i : ℕ) (hi : i+2 < m) :
      Good S (C i) ∧ ∀ z ∈ sides S (C i), z ≠ u → z ≠ r i → Tri S (flip (C i) z) := by
    have f := h.face i (by omega)
    exact (hg i hi).2.2.2.2 _ f.third f.pr.symm (right_mem_line _ _)
      (h.between_good hi (ht i hi)) _ f.second f.pq.symm f.qr _ (hu i (by omega)).swap.swap_last
  have hN := h.next_at hs hu ht (fun i hi => (hC i hi).1)
  obtain ⟨w,hw⟩ := hN.fixed_at hs (by omega) (by
    intro i hi
    have f := hN.face i (by omega)
    exact (hC i (by omega)).2 _ f.third f.pr.symm f.qr.symm)
  refine ⟨u,v,hm,h.central,hd,hu,hv,?_⟩
  intro i hi
  change i+4 < m at hi
  exact Or.inl ⟨w,hw i (by omega),hw (i+1) (by omega),hw (i+2) (by omega)⟩

theorem valid_refined (h : Row S m p q r A 0) (hs : Spans S) (hm : 5 ≤ m)
    (hd : ∀ i j, i < m → j < m → i ≠ j → line p (q i) ≠ line p (q j))
    (hg : ∀ i, i+1 < m → RefinedGate S (A i) p (line p (q (i+1)))) :
    ∃ u v, (Run.mk m q r u v).Valid S p := by
  exact h.valid_end hs hm hd (fun i hi => (hg i hi).2.1) (fun i hi => hg i (by omega))

end Row

namespace Sweep

variable (w : Sweep S p) {a b : ℕ}

theorem run_end (hs : Spans S) (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hgood : ∀ j, a ≤ j → j+1 < b → Good S (w.A j) ∧ Good S (flip (w.A j) p))
    (hg : ∀ j, a ≤ j → j+2 < b → RefinedGate S (w.A j) p (w.L (j+1))) :
    ∃ v : Run, v.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ v.partners := by
  have hh (j : ℕ) (hj : a ≤ j) (hj' : j+1 < b) : Patch S (w.A j) 0 := (hgood j hj hj').1
  have hname (j : ℕ) : ∃ q r, j < b-a → w.Named a b (a+j) q r := by
    by_cases hj : j < b-a
    · obtain ⟨q,r,h⟩ := w.name (by omega) hb hh (Nat.le_add_right _ _) (by omega : a+j < b)
      exact ⟨q,r,fun _ => h⟩
    · exact ⟨p,p,fun h => (hj h).elim⟩
  choose q r h using hname
  have hd (i j : ℕ) (hi : i < b-a) (hj : j < b-a) (hne : i ≠ j) :
      Orchard.line p (q i) ≠ Orchard.line p (q j) := by
    rw [(h i hi).2.1,(h j hj).2.1]
    exact w.distinct _ _ (by omega) (by omega) (by omega)
  have hrow : Row S (b-a) p q r (fun j => w.A (a+j)) 0 := by
    refine ⟨fun j hj => (h j hj).1,?_,fun j hj => hh _ (by omega) (by omega),?_⟩
    · intro j hj
      have h₁ := h j (by omega)
      have h₂ := h (j+1) hj
      have h₃ := h₂.2.2.1 (by omega)
      rw [show a+(j+1)-1 = a+j by omega] at h₃
      refine ⟨(hh (a+j) (by omega) (by omega)).tri,(w.wall (a+j) (by omega)).2,
        h₁.2.2.2 (by omega),h₃,h₁.1.pr,h₂.1.pq,?_⟩
      intro he
      apply hd j (j+1) (by omega) hj (by omega)
      rw [← he]
      exact line_unique ⟨p,q j,h₁.1.pq,rfl⟩ (left_mem_line _ _) h₁.1.col h₁.1.pr
    · intro j hj
      have h₂ := h (j+1) (by omega)
      rw [← Nat.add_assoc]
      exact w.flip_pair (by omega) h₂.1 (by rw [h₂.2.1,Nat.add_assoc])
  obtain ⟨u,v,hv⟩ := hrow.valid_end hs (by omega) hd
    (fun i hi => (hgood (a+i) (by omega) (by omega)).2) (by
    intro i hi
    rw [(h (i+1) (by omega)).2.1,← Nat.add_assoc]
    exact hg (a+i) (by omega) (by omega))
  refine ⟨_,hv,?_⟩
  intro i ha hi t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hj : j < b-a := by omega
  have h₁ := h j hj
  unfold block at ht
  split at ht
  · obtain ⟨htp,ht⟩ := mem_erase.mp ht
    obtain ⟨ht,hl⟩ := mem_pointsOn.mp ht
    rw [← h₁.2.1] at hl
    rcases ((h₁.1.mem_iff ht).mp hl).resolve_left htp with he|he
    · subst t; exact Run.q_mem hj
    · subst t; exact Run.r_mem hj
  · exact (notMem_empty _ ht).elim

theorem run_refined (hs : Spans S) (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hg : ∀ j, a ≤ j → j+1 < b → RefinedGate S (w.A j) p (w.L (j+1))) :
    ∃ v : Run, v.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ v.partners := by
  exact w.run_end hs hab hb (fun j hj hj' => ⟨(hg j hj hj').1,(hg j hj hj').2.1⟩)
    (fun j hj hj' => hg j hj (by omega))

theorem strips_refined (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(gapCost w.m (fun i => RefinedGate S (w.A i) p (w.L (i+1)))+1)+defectDegree S p :=
  partition_runs hp (w.small_block hp) w.all_blocks fun _ _ => w.run_refined hs

end Sweep
end Orchard.Dual

#print axioms Orchard.Dual.Tri.between_good
#print axioms Orchard.Dual.Row.between_good
#print axioms Orchard.Dual.Row.valid_end
#print axioms Orchard.Dual.Row.valid_refined
#print axioms Orchard.Dual.Sweep.run_end
#print axioms Orchard.Dual.Sweep.run_refined
#print axioms Orchard.Dual.Sweep.strips_refined
