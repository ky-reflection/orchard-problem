import research.phase86.Core
import Mathlib.Data.Nat.Sqrt

namespace OrchardAudit86.GP.Rich

def sweepConst (P V : ℕ) : ℕ :=
  2*(1+2*P+P*(3+P)) + 4*P*V*(32*(P*(3+P)))^2 + 16*P*V

theorem threshold {A n k : ℕ} (ha : 1 ≤ A) (hk : (16*A)^2 ≤ k) (hn : k ≤ n) :
    ∃ g : ℕ, 16*A ≤ g ∧ 16*A*g ≤ k ∧ g^2 ≤ n ∧
       (k ≤ 32*A*g ∨ n ≤ 4*g^2) := by
  let g := min (k/(16*A)) (Nat.sqrt n)
  have pos : 0 < 16*A := by omega
  have h₁ : 16*A ≤ g := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le pos).mpr (by simpa [pow_two] using hk)
    · exact Nat.le_sqrt.mpr (by simpa [pow_two] using hk.trans hn)
  refine ⟨g,h₁,?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp (min_le_left _ _)
  · exact (Nat.pow_le_pow_left (min_le_right _ _) _).trans (Nat.sqrt_le' n)
  rcases le_total (k/(16*A)) (Nat.sqrt n) with h|h
  · left
    have e : g = k/(16*A) := min_eq_left h
    have l := Nat.lt_div_mul_add (a := k) pos
    rw [← e] at l
    nlinarith [Nat.mul_le_mul_left A (show 1 ≤ g by omega)]
  · right
    have e : g = Nat.sqrt n := min_eq_right h
    have h' := Nat.lt_succ_sqrt' n
    rw [← e] at h'
    nlinarith [show 1 ≤ g by omega]

theorem blocks_cost (m I g : ℕ) :
    ((2*m+I/g^2)/g+1)*g^2 ≤ 2*m*g + (I/g^2)*g + g^2 := by
  have h := Nat.mul_le_mul_right g (Nat.div_mul_le_self (2*m + I/g^2) g)
  calc
    _ = ((2*m+I/g^2)/g*g)*g + g^2 := by ring
    _ ≤ (2*m+I/g^2)*g + g^2 := Nat.add_le_add_right h _
    _ = _ := by ring

theorem absorb {m I k g A n : ℕ} (hr : k*m ≤ I) (hg : 16*A ≤ g)
    (hs : 16*A*g ≤ k) (hn : g^2 ≤ n) :
    2*A*(((2*m+I/g^2)/g+1)*g^2) ≤ I + 2*A*n := by
  have h₁ := (Nat.mul_le_mul_right m hs).trans hr
  have h₂ : 16*A*((I/g^2)*g) ≤ I := (Nat.mul_le_mul_right ((I/g^2)*g) hg).trans
    (by rw [show g*(I/g^2*g) = I/g^2*g^2 by ring]; exact Nat.div_mul_le_self I (g^2))
  have h₃ := Nat.mul_le_mul_left (2*A) hn
  apply (Nat.mul_le_mul_left (2*A) (blocks_cost m I g)).trans
  linarith only [h₁,h₂,h₃,Nat.zero_le I]

theorem move_cost {k g A n : ℕ} (V : ℕ) (hpos : 0 < g)
    (h : k ≤ 32*A*g ∨ n ≤ 4*g^2) :
    V*n^2/g^2*k^2 ≤ V*(32*A)^2*n^2 + 4*V*n*k^2 := by
  have hz := Nat.div_mul_le_self (V*n^2) (g^2)
  rcases h with h|h
  · apply le_trans _ (Nat.le_add_right _ _)
    apply (Nat.mul_le_mul_left (V*n^2/g^2) (Nat.pow_le_pow_left h 2)).trans
    calc
      _ = V*n^2/g^2*g^2*(32*A)^2 := by ring
      _ ≤ V*n^2*(32*A)^2 := Nat.mul_le_mul_right _ hz
      _ = _ := by ring
  · have h' : V*n^2/g^2 ≤ 4*V*n := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
      apply hz.trans
      calc
        _ = V*n*n := by ring
        _ ≤ V*n*(4*g^2) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    exact (Nat.mul_le_mul_right _ h').trans (Nat.le_add_left _ _)

theorem solve {m I k P V n : ℕ} (hp : 1 ≤ P)
    (hk : (16*(P*(3+P)))^2 ≤ k) (hn : k ≤ n) (hr : k*m ≤ I)
    (sweep : ∀ g : ℕ, 1 ≤ g → I ≤ n + P *
      (2*(n+V*n^2/g^2) + (3+P)*(((2*m+I/g^2)/g+1)*g^2))) :
    I*k^2 ≤ sweepConst P V*(n*k^2+n^2) := by
  let A := P*(3+P)
  have ha : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by unfold A; positivity)
  obtain ⟨g,hg,hs,hgn,h⟩ := threshold ha hk hn
  have gp : 0 < g := by omega
  have h₁ := absorb hr hg hs hgn
  have h₂ := sweep g gp
  have h₃ : I ≤ 2*(1+2*P+A)*n + 4*P*(V*n^2/g^2) := by
    unfold A at h₁ ⊢
    linarith only [h₁,h₂]
  have h₄ := Nat.mul_le_mul_left (4*P) (move_cost V gp h)
  have h₅ := Nat.mul_le_mul_right (k^2) h₃
  have h₆ := Nat.zero_le (2*(1+2*P+A)*n^2 + 4*P*V*(32*A)^2*n*k^2 + 16*P*V*n^2)
  unfold A at h₄ h₅ h₆
  unfold sweepConst
  linarith only [h₄,h₅,h₆]

#print axioms threshold
#print axioms blocks_cost
#print axioms absorb
#print axioms move_cost
#print axioms solve
end OrchardAudit86.GP.Rich
