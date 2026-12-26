import research.phase86.GPArcShort
import research.phase86.GPArcPackets

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section
variable {S : Finset Point} {F : Finset (Finset Point)}

theorem incidence_sq (hf : ∀ X ∈ F, Support S X) :
    (∑ X ∈ F, X.card)^2 ≤ S.card*((∑ X ∈ F, X.card)+9*F.card^2) := by
  let f := fun p : Point => F.filter fun X => p ∈ X
  have pair (X Y : Finset Point) (he : X ≠ Y) :
      (S.filter fun p => X ∈ f p ∧ Y ∈ f p).card ≤ 9 := by
    by_cases hn : (S.filter fun p => X ∈ f p ∧ Y ∈ f p).Nonempty
    · obtain ⟨p,hp⟩ := hn
      obtain ⟨_,hx,hy⟩ := mem_filter.mp hp
      apply le_trans _ ((hf X (mem_filter.mp hx).1).nine (hf Y (mem_filter.mp hy).1) he)
      apply card_le_card
      intro q hq
      obtain ⟨_,hx',hy'⟩ := mem_filter.mp hq
      exact mem_inter.mpr ⟨(mem_filter.mp hx').2,(mem_filter.mp hy').2⟩
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; decide
  have h := Rich.off_cost S F f (fun _ _ => filter_subset _ _) pair
  have cnt : (∑ X ∈ F, X.card) = ∑ p ∈ S, (f p).card :=
    Rich.count_hits F S id (fun X hx => (hf _ hx).sub)
  rw [cnt]
  have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) (fun p => ((f p).card:ℤ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  have c' : (∑ p ∈ S, (f p).card)^2 ≤ S.card * ∑ p ∈ S, (f p).card^2 := by
    exact_mod_cast c
  apply c'.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.add_le_add_left h _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [offDiag_card,sq]
  omega

theorem volume_charge {v n t g : ℕ} (h : v^2 ≤ n*(v+9*t^2)) (hg : 1 ≤ g) :
    v*g ≤ 4*(n*g^2+t^2) := by
  by_contra! bad
  have h₁ : 4*n*g < v := by
    refine Nat.lt_of_mul_lt_mul_right (show 4*n*g*g < v*g from ?_)
    linarith only [bad,Nat.zero_le (t^2)]
  have hv : 0 < v := Nat.zero_lt_of_lt h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ hv
  have h₃ := Nat.mul_le_mul_left n (show 4*t^2 ≤ v*g by linarith only [bad,Nat.zero_le (n*g^2)])
  have h₄ := Nat.mul_le_mul_left (n*v) hg
  linarith only [h,h₂,h₃,h₄,Nat.zero_le (n*v*g)]

def sweepK (A P : ℕ) := 605*A + 5*P + 1

theorem sweep_cost {W v n t g A P : ℕ} (hg : 1 ≤ g)
    (hc : v^2 ≤ n*(v+9*t^2))
    (hw : W*g^2 ≤ 594*t^2*A + (v+7*n*g^2)*A*g + (v+n*g^2)*P*g) :
    W*g^2 ≤ sweepK A P*(t^2+n*g^3) := by
  have hs := volume_charge hc hg
  have h₁ := Nat.mul_le_mul_right (A+P) hs
  have h₂ := Nat.mul_le_mul_left (n*(A+P)) (Nat.pow_le_pow_right hg (by decide : 2 ≤ 3))
  have h₃ := Nat.zero_le ((7*A+P+1)*t^2+(594*A+1)*n*g^3)
  unfold sweepK
  linarith only [hw,h₁,h₂,h₃]

theorem Packets.sweep {start : Finset Point → Finset Point}
    {Q : Finset Point → Point → Finset Point} {A P : ℕ} (h : Packets S F start Q A P)
    (G : Finset (Finset Point)) (hG : G ⊆ F) {g : ℕ} (hg : 1 ≤ g) :
    (∑ X ∈ G, (start X).card)*g^2 ≤ sweepK A P*(G.card^2+S.card*g^3) := by
  obtain ⟨w,a,ha,hcnt⟩ := h.coverage G hG
  apply (Nat.mul_le_mul_right (g^2) hcnt).trans
  exact sweep_cost hg (incidence_sq (fun X hx => h.support X (hG hx))) (ha.sweep hg)

#print axioms incidence_sq
#print axioms volume_charge
#print axioms sweep_cost
#print axioms Packets.sweep
end
end OrchardAudit86.GP.Arc
