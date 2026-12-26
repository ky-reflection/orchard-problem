import research.phase81.Geometry
import research.translation.Phase7Recovery

/- All three missing geometric inputs are arguments of 'stability_if'.
   No witness to those inputs is constructed by this file. -/
namespace OrchardAudit86
open Finset Orchard Orchard.RealRows Orchard.RealRows.Phase81
open Orchard.RealRows.TheoremC Orchard.ProjectiveCubic
open scoped Classical

theorem maxLine_sq (S : Finset Point) :
    maxLine S ^ 2 ≤ 2 * defects S + S.card + 9 := by
  unfold maxLine
  by_cases he : (lines S).Nonempty
  · obtain ⟨l,hl,e⟩ := exists_mem_eq_sup (lines S) he (fun l => (pointsOn S l).card)
    rw [e]
    by_cases h : (pointsOn S l).card = 3
    · rw [h]; omega
    have hp := card_le_card (offDiag_subset_defect (mem_lines.mp hl).1 h)
    rw [offDiag_card, card_defectPairs] at hp
    have hc : (pointsOn S l).card ≤ S.card := card_le_card (filter_subset _ _)
    rw [sq]
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, sup_empty]
    change (0:ℕ)^2 ≤ _
    omega

theorem budget_ok (S : Finset Point) (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card^2) :
    30000 * budget S ≤ S.card := by
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 30000)]
  rw [ceiling (by omega) (by omega)]
  have h := Nat.mul_le_mul_right S.card
    (show S.card ≤ (S.card / 30000) * 30000 + 29999 by omega)
  have hn' := Nat.mul_le_mul_right S.card hn
  nlinarith only [h,hd,hn',Nat.zero_le S.card]

theorem trace_on_failure (S : Finset Point) (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card^2) (fail : ¬ Conclusion S) :
    (∀ C : Curve, (zeroSet S C.F).card < 102 * budget S) ∧
    (∀ Q : Quad, Q.LineFree → 2 * (Q.trace S).card ≤ 181 * budget S) := by
  have hm := budget_ok S hn hd
  constructor
  · intro C
    by_contra! hs
    exact fail (recover_of_seed hm ⟨C,hs⟩)
  · have b : 1 ≤ budget S := le_max_left _ _
    obtain ⟨c,hc⟩ := input b ((ceiling (by omega) b).mp le_rfl) hm
    exact fun Q hQ => conic_bound hc hn hd hQ

theorem large_triples (S : Finset Point) (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card^2) :
    S.card^2 ≤ 7 * triples S := by
  have p := pair_equation S
  rw [Nat.mul_sub, Nat.mul_one] at p
  have h := Nat.mul_le_mul_right S.card hn
  rw [sq] at hd ⊢
  omega

theorem scale_line (S : Finset Point) (k : ℕ)
    (hn : 10 + 4*k^4 ≤ S.card) (hd : 4*k^4*defects S ≤ S.card^2) :
    k^2 * maxLine S ≤ S.card := by
  have p := Nat.mul_le_mul_left (k^4) (maxLine_sq S)
  have q := Nat.mul_le_mul_left (k^4) (show 9 ≤ S.card by omega)
  have r := Nat.mul_le_mul_right S.card hn
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  nlinarith only [p,q,r,hd,Nat.zero_le S.card]

theorem squeeze (N C k D A G B E t : ℕ) (hn : 0 < N) (hk : 100*(C+1) ≤ k)
    (hd : k*(D+N) ≤ N^2)
    (ht : N^2 ≤ 7*t) (ha : A ≤ C*(N+D+B))
    (hg : k*G ≤ 2*C*N^2) (he : k*(B+E) ≤ N^2)
    (hc : t ≤ A+G+E) : False := by
  have a : k*A ≤ 2*C*N^2 := by
    nlinarith only [Nat.mul_le_mul_left k ha,Nat.mul_le_mul_left C hd,
      Nat.mul_le_mul_left C he, Nat.zero_le (k*C*E)]
  have b : k*t ≤ (4*C+1)*N^2 := by
    nlinarith only [Nat.mul_le_mul_left k hc,a,hg,he,Nat.zero_le (k*B)]
  have g : 7*(4*C+1) < k := by omega
  have h := Nat.mul_lt_mul_of_pos_right g (show 0 < N^2 by positivity)
  nlinarith only [h,Nat.mul_le_mul_left k ht,Nat.mul_le_mul_left 7 b]

/-- For a fixed radius k^3, the GP hypothesis is the consequence of (G)
    restricted to k^2 M <= n. The last hypothesis is small-trace coverage
    at that radius, stated quantitatively and independently of AP/GP bounds. -/
theorem stability_if
    (A G : Finset Point → ℕ → ℕ) (B : Finset Point → ℕ)
    (C k₀ : ℕ)
    (ap : ∀ k ≥ k₀, ∃ n₀, ∀ S : Finset Point, n₀ ≤ S.card → A S k ≤ C*(S.card + defects S + B S))
    (gp : ∀ k ≥ k₀, ∃ n₀, ∀ S : Finset Point, n₀ ≤ S.card → k^2 * maxLine S ≤ S.card →
      k * G S k ≤ 2*C*S.card^2)
    (cover : ∀ k ≥ k₀, ∃ n₀ K : ℕ, ∀ S : Finset Point,
      n₀ ≤ S.card → K * defects S ≤ S.card^2 →
      (∀ C' : Curve, (zeroSet S C'.F).card < 102 * budget S) →
      (∀ Q : Quad, Q.LineFree → 2 * (Q.trace S).card ≤ 181 * budget S) →
      ∃ E : ℕ, k * (B S + E) ≤ S.card^2 ∧ triples S ≤ A S k + G S k + E) :
    ∃ N K : ℕ, 0 < K ∧ ∀ S : Finset Point, N ≤ S.card →
      K * defects S ≤ S.card^2 → Conclusion S := by
  let k := k₀ + 100*(C+1)
  have hk : k₀ ≤ k := by unfold k;omega
  obtain ⟨na,ha⟩ := ap k hk
  obtain ⟨ng,hg⟩ := gp k hk
  obtain ⟨nb,K,hb⟩ := cover k hk
  refine ⟨na+ng+nb+1000000000+4*k^4+2*k, K+1000000000+4*k^4+2*k, by omega, ?_⟩
  intro S hn hd
  have d : 1000000000 * defects S ≤ S.card^2 :=
    (Nat.mul_le_mul_right _ (by omega)).trans hd
  by_contra fail
  obtain ⟨tr,co⟩ := trace_on_failure S (by omega) d fail
  obtain ⟨E,he,hc⟩ := hb S (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans hd) tr co
  have hM := scale_line S k (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans hd)
  have hu := Nat.mul_le_mul_right S.card (show 2*k ≤ S.card from (Nat.le_add_left _ _).trans hn)
  have hv : 2*k*defects S ≤ S.card^2 := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hd
  exact squeeze _ C k _ _ _ _ E _ (by omega) (by unfold k;omega)
    (by nlinarith only [hu,hv]) (large_triples S (by omega) d)
    (ha S (by omega)) (hg S (by omega) hM) he hc

#print axioms maxLine_sq
#print axioms budget_ok
#print axioms trace_on_failure
#print axioms large_triples
#print axioms scale_line
#print axioms squeeze
#print axioms stability_if
end OrchardAudit86
