import research.phase86.GPArcCost

/-! No asymptotics are implicit. The low endpoint of a shell can be
arbitrary. The subtractive term in dyadic_aux pays all linear terms. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

theorem optimize {C n t u : ℕ} (hc : 1 ≤ C) (hn : 1 ≤ n)
    (h : ∀ g : ℕ, 1 ≤ g → t*u*g^2 ≤ C*(t^2+n*g^3)) :
    t*u^3 ≤ 32*C^3*(n*u^2+n^2) := by
  by_cases he : t*u ≤ 2*C*n
  · have hc' : C ≤ C^3 := le_self_pow₀ hc (by decide)
    calc
      _ = t*u*u^2 := by ring
      _ ≤ 2*C*n*u^2 := Nat.mul_le_mul_right _ he
      _ = 2*C*(n*u^2) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have ht : 0 < t := Nat.pos_iff_ne_zero.mpr (by intro e; simp [e] at he)
  let g := (t*u)/(2*C*n)
  have hp : 0 < 2*C*n := by positivity
  have hg : 1 ≤ g := (Nat.le_div_iff_mul_le hp).mpr (by rw [one_mul]; exact (lt_of_not_ge he).le)
  have hu : t*u ≤ 4*C*n*g := by
    have hh : t*u < g*(2*C*n)+2*C*n := Nat.lt_div_mul_add hp
    linarith only [hh,Nat.mul_le_mul_left (2*C*n) hg]
  have hlo : g*(2*C*n) ≤ t*u := Nat.div_mul_le_self _ _
  have hbound : t*u*g^2 ≤ 2*C*t^2 := by
    linarith only [h g hg,Nat.mul_le_mul_right (g^2) hlo]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
  calc
    _ = t*u*(t*u)^2 := by ring
    _ ≤ t*u*(4*C*n*g)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = 16*C^2*n^2*(t*u*g^2) := by ring
    _ ≤ 16*C^2*n^2*(2*C*t^2) := Nat.mul_le_mul_left _ hbound
    _ = 32*C^3*n^2*t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

def arcK (A P : ℕ) := 32*(sweepK A P)^3

variable {S : Finset Point} {F : Finset (Finset Point)}
variable {start : Finset Point → Finset Point} {Q : Finset Point → Point → Finset Point}
variable {A P : ℕ}

theorem Packets.rich (h : Packets S F start Q A P) (hn : 1 ≤ S.card)
    {G : Finset (Finset Point)} (sub : G ⊆ F) {u : ℕ} (hr : ∀ X ∈ G, u ≤ (start X).card) :
    G.card*u^3 ≤ arcK A P*(S.card*u^2+S.card^2) := by
  have hs : G.card*u ≤ ∑ X ∈ G, (start X).card := by
    simpa using sum_le_sum hr
  exact optimize (Nat.succ_pos _) hn (fun g hg => (Nat.mul_le_mul_right _ hs).trans (h.sweep G sub hg))

variable {ι : Type*}

def tailMass (F : Finset ι) (r : ι → ℕ) (L : ℕ) :=
  ∑ X ∈ F.filter (fun X => L ≤ r X), r X ^ 2

theorem tail_empty {F : Finset ι} {r : ι → ℕ} {M L : ℕ}
    (hr : ∀ X ∈ F, r X ≤ M) (hl : M < L) : tailMass F r L = 0 := by
  unfold tailMass
  rw [filter_eq_empty_iff.mpr (fun X hx => not_le.mpr ((hr X hx).trans_lt hl)),sum_empty]

theorem shell {F : Finset ι} {r : ι → ℕ} {K n : ℕ}
    (h : ∀ G ⊆ F, ∀ u : ℕ, (∀ X ∈ G, u ≤ r X) → G.card*u^3 ≤ K*(n*u^2+n^2))
    (L : ℕ) :
    L*tailMass F r L ≤ 4*K*(n*L^2+n^2)+L*tailMass F r (2*L) := by
  let G := (F.filter fun X => L ≤ r X).filter fun X => r X < 2*L
  have e : ((F.filter fun X => L ≤ r X).filter fun X => ¬r X < 2*L) =
      F.filter fun X => 2*L ≤ r X := by
    ext X
    simp only [mem_filter,not_lt]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,(by omega : L ≤ 2*L).trans p.2⟩,p.2⟩⟩
  have eq : tailMass F r L = (∑ X ∈ G, r X^2) + tailMass F r (2*L) := by
    unfold tailMass G
    rw [← e]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hs : G ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have cnt := h G hs L (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  have cap : (∑ X ∈ G, r X^2) ≤ G.card*(2*L)^2 := by
    apply le_trans _ (le_of_eq (show (∑ _X ∈ G, (2*L)^2) = G.card*(2*L)^2 by simp))
    exact sum_le_sum (fun _ hX => Nat.pow_le_pow_left (mem_filter.mp hX).2.le 2)
  rw [eq,mul_add]
  apply Nat.add_le_add_right
  apply (Nat.mul_le_mul_left L cap).trans
  linarith only [cnt]

theorem dyadic_aux {F : Finset ι} {r : ι → ℕ} {K n M : ℕ}
    (h : ∀ G ⊆ F, ∀ u : ℕ, (∀ X ∈ G, u ≤ r X) → G.card*u^3 ≤ K*(n*u^2+n^2))
    (hr : ∀ X ∈ F, r X ≤ M) (j L : ℕ) (hl : 1 ≤ L) (hg : L ≤ 2*M) (hj : M < L+j) :
    L*tailMass F r L + 4*K*n*L^2 ≤ 8*K*(n*M*L+n^2) := by
  induction j generalizing L with
  | zero =>
    rw [tail_empty hr (by omega)]
    linarith only [Nat.mul_le_mul_left (4*K*n*L) hg,Nat.zero_le (K*n^2)]
  | succ j ih =>
    by_cases hx : M < L
    · rw [tail_empty hr hx]
      linarith only [Nat.mul_le_mul_left (4*K*n*L) hg,Nat.zero_le (K*n^2)]
    have step := ih (2*L) (by omega) (by omega) (by omega)
    linarith only [step,shell h L]

theorem Packets.tail (h : Packets S F start Q A P) (hn : 1 ≤ S.card)
    {M L : ℕ} (hr : ∀ X ∈ F, (start X).card ≤ M) (hl : 1 ≤ L) :
    L*tailMass F (fun X => (start X).card) L ≤ 8*arcK A P*(S.card*M*L+S.card^2) := by
  by_cases he : M < L
  · rw [tail_empty hr he,mul_zero]
    exact Nat.zero_le _
  have H := dyadic_aux (K := arcK A P) (n := S.card)
    (fun _ hg _ hu => h.rich hn hg hu) hr M L hl (by omega) (by omega)
  exact (Nat.le_add_right _ _).trans H

#print axioms optimize
#print axioms Packets.rich
#print axioms tail_empty
#print axioms shell
#print axioms dyadic_aux
#print axioms Packets.tail
end
end OrchardAudit86.GP.Arc
