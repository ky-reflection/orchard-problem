import research.translation.CChordEdges
import research.translation.CRealBranches

/-! Large conics are excluded by counting incidences of ordered windows
under exterior chord involutions. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace Chords
variable {S : Finset Point} {Q : Quad}

theorem internal (h : Q.LineFree) (S : Finset Point) :
    let X := Q.trace S
    X.card * X.card ≤ X.card * ((S \ X).card + 1) + 2 * defects S := by
  let X := Q.trace S
  have sub : X ⊆ S := Q.trace_subset S
  have row (p) (hp : p ∈ X) : X.card ≤ (S \ X).card + 1 + defectDegree S p := by
    have hu : (X.erase p \ defectNeighbors S p).card ≤ (S \ X).card := by
      apply mate_bound (S := S) p
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have he : (pointsOn S (line p x)).card = 3 := by
        by_contra e
        exact hn ((mem_defectNeighbors (sub hp)).mpr (mem_defectPairs.mpr
          ⟨sub hp,sub hx,hne.symm,e⟩))
      obtain ⟨y,hy⟩ := Regular.third (sub hp) (sub hx) hne.symm he
      have off := h.regular hy (Quad.mem_trace.mp hp).2 (Quad.mem_trace.mp hx).2
      exact ⟨y,mem_sdiff.mpr ⟨hy.r_mem,fun h => off (Quad.mem_trace.mp h).2⟩,hy⟩
    have := card_sdiff_add_card_inter (X.erase p) (defectNeighbors S p)
    have := card_le_card (inter_subset_right (s₁ := X.erase p) (s₂ := defectNeighbors S p))
    have := card_erase_add_one hp
    unfold defectDegree
    omega
  have hi := sum_le_sum row
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at hi
  have hm := sum_le_sum_of_subset (f := defectDegree S) sub
  rw [sum_defectDegree] at hm
  exact hi.trans (Nat.add_le_add_left hm _)

theorem outside {c : ArrangementRuns S} (hc : Input S c) (h : Q.LineFree) :
    (∑ z ∈ S \ Q.trace S, (Quantization.missed S (Q.trace S) z).card) ≤ 90 * defects S := by
  have hi := sum_le_sum (s := S \ Q.trace S) (fun p hp =>
    Quantization.missed_le c.system c.paths h hp)
  have hm := hi.trans ((c.system.subset_charge sdiff_subset).trans hc.charge)
  exact_mod_cast hm

private theorem max_small (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card^2) : 1000*(2 * maxLine S + 1) ≤ S.card := by
  by_cases small : maxLine S ≤ 3
  · omega
  have bound : maxLine S * (maxLine S - 1) ≤ 2 * defects S := by
    unfold maxLine at *
    obtain ⟨l,hl,heq⟩ := exists_mem_eq_sup (lines S) (show (lines S).Nonempty by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at small
      exact small (by decide)) (fun l => (pointsOn S l).card)
    rw [heq] at small ⊢
    have he := card_le_card (offDiag_subset_defect (S := S) (mem_lines.mp hl).1 (by omega))
    rw [Nat.mul_sub_one]
    rwa [offDiag_card,card_defectPairs] at he
  have hm := Nat.mul_le_mul_left (maxLine S) (show maxLine S ≤ 2*(maxLine S-1) by omega)
  have hsq : (10000 * maxLine S)^2 ≤ S.card^2 := by nlinarith only [bound,hd,hm]
  have h := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  omega

private theorem many_exterior {n q r d : ℕ} (hn : 1000000000 ≤ n) (hd : 1000000000*d ≤ n^2)
    (big : n < 4*q) (sum : r+q = n) (pair : q*q ≤ q*(r+1)+2*d) : n ≤ 4*r := by
  by_contra! bad
  have h1 := Nat.mul_le_mul_left q (show 2*r + 2 + n ≤ 2*q + 2 by omega)
  have h2 := Nat.mul_le_mul_right n (show n ≤ 4*q by omega)
  have h3 := Nat.mul_le_mul_left n hn
  nlinarith only [h1,h2,h3,hd,pair,show q ≤ n by omega,hn]

private theorem dense {n t r d i : ℕ} (hn : 1000000000 ≤ n) (hd : 1000000000*d ≤ n^2)
    (ht : n ≤ 5*t) (hr : n ≤ 4*r) (hr' : r ≤ n)
    (h : r*t ≤ i + 10*r + 6*(90*d)) : n*t ≤ 8*i := by
  have h1 := Nat.mul_le_mul_right t hr
  have h2 := Nat.mul_le_mul_left n ht
  have h3 := Nat.mul_le_mul_left n hn
  nlinarith only [h1,h2,h3,h,hr',hd]

private theorem impossible {n t l i : ℕ} (hn : 0 < n) (ht : 0 < t) (hs : t ≤ n)
    (hl : 1000*(2*l+1) ≤ n) (hd : n*t ≤ 8*i) (he : i^2 ≤ t^2*(t*(2*l+1))) : False := by
  have h1 := Nat.pow_le_pow_left hd 2
  have h2 := Nat.mul_le_mul_left (t^2*t) hl
  have h3 := Nat.mul_le_mul_left (t^2*n) hs
  have hp := mul_pos (pow_pos hn 2) (pow_pos ht 2)
  nlinarith only [h1,h2,h3,hp,he]

theorem exclude {c : ArrangementRuns S} (hc : Input S c) (h : Q.LineFree)
    (hn : 1000000000 ≤ S.card) (hd : 1000000000 * defects S ≤ S.card^2) :
    4*(Q.trace S).card ≤ S.card := by
  by_contra! hbig
  let X := Q.trace S
  let O := S \ X
  have sub : X ⊆ S := Q.trace_subset S
  have sum : O.card + X.card = S.card := card_sdiff_add_card_eq_card sub
  have hr := many_exterior hn hd hbig sum (internal h S)
  change S.card < 4 * X.card at hbig
  obtain ⟨o,ho,p,hp,hop⟩ := one_lt_card.mp (show 1 < X.card by omega)
  let T := X.erase o
  have e : Setting S X T O Q o := ⟨rfl,rfl,rfl⟩
  obtain ⟨q⟩ := chart h (Quad.mem_trace.mp ho).2 (Quad.mem_trace.mp hp).2 hop.symm
  have ht : T.Nonempty := ⟨p,mem_erase.mpr ⟨hop.symm,hp⟩⟩
  obtain ⟨w⟩ := windows ht (show Set.InjOn q.param ↑T from fun x hx y hy =>
    q.inj (e.onT hx).1 (e.onT hx).2 (e.onT hy).1 (e.onT hy).2)
  have hl := sum_le_sum (s := O) (fun z _ => live_bound e.trim S w z)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← Grid.rowCount] at hl
  have hmiss : (∑ z ∈ O, (Quantization.missed S X z).card) ≤ 90 * defects S := outside hc h
  have e1 := e.mass q w
  have et : T.card + 1 = X.card := card_erase_add_one ho
  have hlow : S.card*T.card ≤ 8 * Grid.mass T T (Link S O w) :=
    dense hn hd (by omega) hr (by omega) (by omega)
  have hu := upper e q w (by omega) ht
  exact impossible (by omega) (card_pos.mpr ht) (by omega) (max_small hn hd) hlow hu

end Chords

theorem conic_goal : ConicGoal := by
  refine ⟨trimThreshold + 1000000000,?_⟩
  intro S c hn hd hc _ Q hq
  have hs : 1000000000 ≤ S.card := by omega
  have ht : trimThreshold ≤ S.card := (Nat.le_add_right _ _).trans hn
  have h : 1^5000 ≤ S.card^2499 := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (by omega)
  have he := scale (k := 1) (n := S.card) (d := defects S) (M := 1000000000) ht h hd
  rw [Nat.mul_one] at he
  exact Chords.exclude hc hq hs he

theorem conditional_two (pencils : PencilGoal) (grids : GridGoal) : Statement :=
  conditional_three conic_goal pencils grids

#print axioms conic_goal
#print axioms conditional_two
end Orchard.RealRows.TheoremC
