import research.translation.ExactCollision

/-! Exact collisions for the entire line multiplicity distribution. -/
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

/-- The decoder sees a count for every multiplicity at least two. -/
abbrev Profile := {k : ℕ // 2 ≤ k} → ℕ
def profile (S : Finset Point) : Profile := fun k => (linesOfSize S k.val).card

variable {S T : Finset Point} {L : ℝ}

theorem at_most_three (h : highLines S = ∅) (l : Set Point) (hl : IsLine l) :
    (pointsOn S l).card ≤ 3 := by
  by_contra! b
  exact notMem_empty l (h ▸ mem_highLines.mpr ⟨hl,b⟩ : l ∈ (∅ : Finset (Set Point)))

theorem no_large (h : highLines S = ∅) (k : ℕ) (hk : 4 ≤ k) :
    linesOfSize S k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨a,b⟩ := (mem_linesOfSize (by omega : 2 ≤ k)).mp hl
  have := at_most_three h l a
  omega

theorem ordinary_count (h : highLines S = ∅) :
    (linesOfSize S 2).card + 3*(linesOfSize S 3).card = S.card.choose 2 := by
  have r : richCost S = 0 := by
    unfold richCost
    have v : (lines S).filter (fun l => 5 ≤ (pointsOn S l).card) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨a,b⟩ := mem_filter.mp hl
      have := at_most_three h l (mem_lines.mp a).1
      omega
    rw [v,sum_empty]
  obtain ⟨a,b,_⟩ := raw_defect S
  unfold defects ordinaryLines at b
  rw [r,no_large h 4 le_rfl,card_empty] at b
  omega

theorem same_profile (hs : highLines S = ∅) (ht : highLines T = ∅) (n : S.card = T.card)
    (t : (linesOfSize S 3).card = (linesOfSize T 3).card) : profile S = profile T := by
  funext k
  obtain ⟨k,h⟩ := k
  change (linesOfSize S k).card = (linesOfSize T k).card
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|b
  · have u := ordinary_count hs
    rw [n,t] at u
    exact Nat.add_right_cancel (u.trans (ordinary_count ht).symm)
  · exact t
  rw [no_large hs _ b,no_large ht _ b]

/-- Discard the finite prefix before the two open decoding balls are valid.
All assertions about each pair then hold for every index. -/
theorem profile_pairs (hl : 1 ≤ L) :
    ∃ P Q : ℕ → Finset Point,
      Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => (Q i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      Tendsto (fun i => normalized (Q i)) atTop (𝓝 (L/2)) ∧
      ∀ i, (P i).card = (Q i).card ∧ profile (P i) = profile (Q i) ∧
        highLines (P i) = ∅ ∧ highLines (Q i) = ∅ ∧
        weight (P i)+1 = weight (Q i) := by
  obtain ⟨P,Q,n,d,e,a,b,c⟩ := all_scales_simple hl
  obtain ⟨N,h⟩ := eventually_atTop.1 c
  let j (i : ℕ) := i+N
  have t : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have m : Tendsto (fun i => (Q i).card) atTop atTop := n.congr fun i => (a i).1
  refine ⟨P ∘ j,Q ∘ j,n.comp t,m.comp t,d.comp t,e.comp t,fun i => ?_⟩
  obtain ⟨s,u⟩ := a (j i)
  obtain ⟨v,w⟩ := b (j i)
  exact ⟨s,same_profile v w s u,v,w,h _ (Nat.le_add_left _ _)⟩

def ReadsProfile (F : ℕ → Profile → ℤ) (L : ℝ) : Prop :=
  ∀ P : ℕ → Finset Point, Tendsto (fun i => (P i).card) atTop atTop →
    Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) →
    ∀ᶠ i in atTop, F (P i).card (profile (P i)) = (weight (P i):ℤ)

theorem profile_failure (hl : 1 ≤ L) (F : ℕ → Profile → ℤ) :
    ∃ P : ℕ → Finset Point, Tendsto (fun i => (P i).card) atTop atTop ∧
      Tendsto (fun i => normalized (P i)) atTop (𝓝 (L/2)) ∧
      ∀ i, highLines (P i) = ∅ ∧
        F (P i).card (profile (P i)) ≠ (weight (P i):ℤ) := by
  obtain ⟨P,Q,n,_,d,e,h⟩ := profile_pairs hl
  let A (i : ℕ) := if F (P i).card (profile (P i)) = (weight (P i):ℤ)
    then Q i else P i
  have alt (i) : A i = Q i ∨ A i = P i := by unfold A; split <;> simp
  refine ⟨A,n.congr ?_,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro i
    rcases alt i with v|v <;> rw [v]
    exact (h i).1
  · intro ε p
    filter_upwards [Metric.tendsto_nhds.mp d ε p,Metric.tendsto_nhds.mp e ε p] with i a b
    rcases alt i with v|v <;> rw [v] <;> assumption
  intro i
  obtain ⟨s,t,u,v,g⟩ := h i
  unfold A
  split
  · refine ⟨v,?_⟩
    rw [← s,← t]
    omega
  exact ⟨u,by assumption⟩

theorem profile_threshold (lp : 0 < L) :
    (∃ F : ℕ → Profile → ℤ, ReadsProfile F L) ↔ L < 1 := by
  constructor
  · rintro ⟨F,f⟩
    by_contra! h
    obtain ⟨P,n,d,g⟩ := profile_failure h F
    obtain ⟨i,k⟩ := (f P n d).exists
    exact (g i).2 k
  intro h
  exact ⟨fun n t => centered n (t ⟨3,by decide⟩),fun _ hn hd => below lp h _ hn hd⟩

/-- The first pair in the explicit family. Both members are pure deletions. -/
theorem example_342 :
    ∃ S T : Finset Point, S.card = 342 ∧ T.card = 342 ∧
      (linesOfSize S 2).card = 3393 ∧ (linesOfSize S 3).card = 18306 ∧
      profile S = profile T ∧ highLines S = ∅ ∧ highLines T = ∅ ∧
      weight S = 18 ∧ weight T = 19 ∧ S.image lift ⊆ model S ∧ T.image lift ⊆ model T := by
  obtain ⟨S,T,s,t,e,u,v,d,_,a,b⟩ := exact_pair 3 (by decide)
  have p := pure_simple (S := S) (by rw [u]; decide) a
  have q := pure_simple (S := T) (by rw [v]; decide) b
  have z := pair_balance S
  rw [s] at z
  change 6*(linesOfSize S 3).card + 2*defects S + 342 = 342*342 at z
  have r := ordinary_count p
  rw [s,Nat.choose_two_right] at r
  norm_num at d z r
  exact ⟨S,T,s,t,by omega,by omega,same_profile p q (s.trans t.symm) e,p,q,u,v,a,b⟩

#print axioms example_342
#print axioms profile_pairs
#print axioms profile_failure
#print axioms profile_threshold

end Spectrum.Collision
end Orchard.RealRows.TheoremC
