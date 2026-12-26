import research.phase86.GPSTData

/-! Rich events in an ordered ranking. Track labels with identical traces
    are retained in the incidence count. The local point-pair multiplicity
    may be any P. -/
namespace OrchardAudit86.GP.Rich
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

variable {A B : Type*} [DecidableEq B]

theorem count_hits (L : Finset A) (U : Finset B) (f : A → Finset B)
    (sub : ∀ a ∈ L, f a ⊆ U) :
    (∑ a ∈ L, (f a).card) = ∑ p ∈ U, (L.filter (fun a => p ∈ f a)).card := by
  calc
    _ = ∑ a ∈ L, ∑ p ∈ U, if p ∈ f a then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha)]
      simp
    _ = _ := by rw [sum_comm]; simp

theorem off_cost (L : Finset A) (U : Finset B) (f : A → Finset B)
    (sub : ∀ a ∈ L, f a ⊆ U) {P : ℕ}
    (pair : ∀ p q, p ≠ q → (L.filter (fun a => p ∈ f a ∧ q ∈ f a)).card ≤ P) :
    ∑ a ∈ L, (f a).offDiag.card ≤ P * U.card^2 := by
  have sub' : ∀ a ∈ L, (f a).offDiag ⊆ U.offDiag := by
    intro a ha p hp
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨sub a ha hx,sub a ha hy,hne⟩
  rw [count_hits L U.offDiag (fun a => (f a).offDiag) sub']
  calc
    _ ≤ ∑ _p ∈ U.offDiag, P := by
      apply sum_le_sum
      intro p hp
      apply le_trans _ (pair p.1 p.2 (mem_offDiag.mp hp).2.2)
      apply card_le_card
      intro a ha
      obtain ⟨h,h'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h,(mem_offDiag.mp h').1,(mem_offDiag.mp h').2.1⟩
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,offDiag_card,pow_two,Nat.mul_comm P]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

namespace Sweep
variable {s : Sweep A} {P k : ℕ}

theorem mass_rich (hr : s.rich k) : k*s.events.card ≤ s.I := by
  unfold I
  rw [count_hits s.labels s.events s.hit s.sub]
  simpa [mul_comm] using (sum_le_sum hr)

theorem trace_pair (hp : s.pair P) (p q : Point) (h : p ≠ q) :
    (s.F.filter (fun X => p ∈ X ∧ q ∈ X)).card ≤ P := by
  apply le_trans _ (hp p q h)
  apply le_trans _ (card_image_le (f := s.hit))
  apply card_le_card
  intro X hx
  obtain ⟨hX,hp',hq'⟩ := mem_filter.mp hx
  obtain ⟨a,ha,hX⟩ := mem_image.mp hX
  subst X
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hp',hq'⟩,rfl⟩

theorem local_incidence (hp : s.pair P) (V : Finset (Finset Point)) (hv : V ⊆ s.F)
    (U : Finset Point) :
    ∑ X ∈ V, (X ∩ U).card ≤ V.card + P*U.card^2 := by
  have pair' (p q : Point) (hne : p ≠ q) :
      (V.filter (fun X => p ∈ X ∩ U ∧ q ∈ X ∩ U)).card ≤ P := by
    apply le_trans _ (trace_pair hp p q hne)
    apply card_le_card
    intro X hX
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨hv hx,(mem_inter.mp h₁).1,(mem_inter.mp h₂).1⟩
  have h := off_cost V U (fun X => X ∩ U) (fun _ _ => inter_subset_right) pair'
  calc
    _ ≤ ∑ X ∈ V, (1+(X ∩ U).offDiag.card) := by
      apply sum_le_sum
      intro X _
      rw [offDiag_card]
      have hh : 2*(X ∩ U).card ≤ 1+(X ∩ U).card * (X ∩ U).card := by
        rcases Nat.eq_zero_or_pos (X ∩ U).card with h'|h'
        · rw [h']; decide
        · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h'
          rw [hn]; nlinarith
      omega
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left h V.card

theorem incidence_traces (hp : s.pair P) :
    s.I ≤ s.labels.card + P * ∑ X ∈ s.F, X.card := by
  let high := s.labels.filter (fun a => 2 ≤ (s.hit a).card)
  have hf : ∀ a ∈ high, s.hit a ∈ s.F := fun a ha =>
    mem_image_of_mem s.hit (mem_filter.mp ha).1
  have low : s.I ≤ s.labels.card + ∑ a ∈ high, (s.hit a).card := by
    calc
      _ ≤ ∑ a ∈ s.labels, (1 + if 2 ≤ (s.hit a).card then (s.hit a).card else 0) := by
        apply sum_le_sum
        intro a _
        split <;> omega
      _ = _ := by simp [sum_add_distrib,← sum_filter,high]
  apply low.trans
  apply Nat.add_le_add_left
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  apply sum_le_sum
  intro X _
  let U := high.filter fun a => s.hit a = X
  have cnt : U.card ≤ P := by
    by_cases hX : 1 < X.card
    · obtain ⟨p,hp',q,hq',hne⟩ := one_lt_card.mp hX
      refine le_trans (card_le_card ?_) (hp p q hne)
      intro a ha
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha').1,by rwa [he],by rwa [he]⟩
    · have hem : U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨ha',he⟩ := mem_filter.mp ha
        have h := (mem_filter.mp ha').2
        rw [he] at h
        omega
      rw [hem,card_empty]; exact Nat.zero_le _
  calc
    _ = ∑ _a ∈ U, X.card := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ cnt


/-- A block gets one free incidence per visitor. Every additional one
    is charged to a point pair inside that block. -/
theorem blocks {K g V : ℕ} (hp : s.pair P) (w : ParamBlocks s.F K g V) :
    ∑ X ∈ s.F, X.card ≤ V + K*(P*g^2) := by
  have hle (X) (hx : X ∈ s.F) :
      X.card ≤ ∑ i ∈ w.I, if X ∈ w.V i then (X ∩ w.B i).card else 0 := by
    let U := fun i => if X ∈ w.V i then X ∩ w.B i else ∅
    have sub : X ⊆ w.I.biUnion U := by
      intro p h
      obtain ⟨i,hi,hv,hp'⟩ := w.covers X hx p h
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      simpa only [U,ite_eq_left hv] using mem_inter.mpr ⟨h,hp'⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply sum_le_sum
    intro i _
    unfold U
    split <;> simp
  apply (sum_le_sum hle).trans
  rw [sum_comm]
  have hi (i) (h : i ∈ w.I) :
      (∑ X ∈ s.F, if X ∈ w.V i then (X ∩ w.B i).card else 0) ≤
        (w.V i).card + P*g^2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (w.valid i h)]
    exact (local_incidence hp (w.V i) (w.valid i h) (w.B i)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (w.block_size i h) 2)) _)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add w.visits_le (Nat.mul_le_mul_right _ w.blocks_le)

/-- ParamRanking groups all simultaneous hits at a sample point by rank.
    Its width budget is the true incidence count, even for repeated traces. -/
theorem sweep_ineq {V g : ℕ} (hp : s.pair P) (w : s.Ranking V) (hg : 1 ≤ g) :
    s.I ≤ s.labels.card + P *
      (2*(s.labels.card + V*s.labels.card^2 / g^2) +
       (3+P)*(((2*s.events.card+s.I/g^2)/g+1)*g^2)) := by
  have hh : 1 ≤ g^2 := one_le_pow₀ hg
  let K := (w.codes (g^2)).card / g + 1
  have hi := blocks hp ((w.sweep hh).schedule.blocks hg)
  have hK : K ≤ (2*s.events.card+s.I/g^2)/g+1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (w.codes_le hh)) _
  apply (incidence_traces hp).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply hi.trans
  calc
    _ = 2*(s.labels.card + V*s.labels.card^2 / g^2) + (3+P)*(K*g^2) := by unfold K; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)) _

end Sweep

#print axioms count_hits
#print axioms off_cost
#print axioms Sweep.mass_rich
#print axioms Sweep.trace_pair
#print axioms Sweep.local_incidence
#print axioms Sweep.incidence_traces
#print axioms Sweep.blocks
#print axioms Sweep.sweep_ineq
end
end OrchardAudit86.GP.Rich
