import research.phase86.HoleStep
/-! Inner and outer lattice holes. The choice of a signed chart is internal. -/
open Finset
namespace OrchardAudit86.Hole

def Interior (R e : ℕ) (p : Pt) : Prop :=
  inside ((R:ℤ)-e) p.1 p.2 (-p.1-p.2)

theorem inner_fit (R t : ℕ) (p : Pt) (hp : Interior R (8*t) p) (r : Rot)
    (d : ℤ) (hd : d ∈ Icc 1 (4*(t:ℤ))) :
    d ≠ 0 ∧ Fits R p r d := by
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  have hr : inside ((R:ℤ) - ↑(8*t : ℕ)) (coord (first r) p)
      (coord (second r) p) (coord (third r) p) := by
    cases r <;> simp only [Interior, inside, first, second, third, coord] at * <;> omega
  exact ⟨by omega, steps_fit R p r d
    (inner_box _ _ _ _ _ _ hr (by omega) (by omega))⟩

theorem inner_bad {R t : ℕ} {E : Finset Pt} {p : Pt} (hp : p ∈ E)
    (hint : Interior R (8*t) p) (hbad : ¬Good R t E p) :
    ∃ i j : Dir, through i p ∈ heavy E t ∧ through j p ∈ heavy E t ∧ i ≠ j := by
  have hh (r : Rot) := failure (n := t) hp hbad r (Icc 1 (4*(t:ℤ)))
    (by rw [Int.card_Icc]; omega) (inner_fit R t p hint r)
  obtain ⟨i, hi⟩ := hh .xy
  obtain ⟨j, hj⟩ := hh .yz
  obtain ⟨k, hk⟩ := hh .zx
  rcases not_universal i j k with h | h
  · exact ⟨_, _, hi, hj, h⟩
  · exact ⟨_, _, hi, hk, h⟩

def Face (R e : ℕ) (p : Pt) (r : Rot) : Prop :=
  let x := coord (first r) p
  let y := coord (second r) p
  let z := coord (third r) p
  (0 ≤ x ∧ 0 ≤ y ∧ z < -(R:ℤ)+e) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ (R:ℤ)-e < z)

set_option maxHeartbeats 1000000 in
theorem choose_face {R e : ℕ} {p : Pt} (hp : ¬ Interior R e p) :
    ∃ r : Rot, Face R e p r := by
  have h : Face R e p .xy ∨ Face R e p .yz ∨ Face R e p .zx := by
    simp only [Interior, inside, Face, coord, first, second, third] at *
    omega
  rcases h with h|h|h
  · exact ⟨.xy, h⟩
  · exact ⟨.yz, h⟩
  · exact ⟨.zx, h⟩

theorem face_trials {R e n : ℕ} {p : Pt} {r : Rot} (h : inBox R p)
    (hf : Face R e p r) (hn : 12*n ≤ R) :
    ∃ D : Finset ℤ, 4*n ≤ D.card ∧ ∀ d ∈ D, d ≠ 0 ∧ Fits R p r d := by
  have h0 := rot_inside R p r h
  rcases hf with hf | hf
  · refine ⟨Icc 1 (4*(n:ℤ)), by rw [Int.card_Icc]; omega, ?_⟩
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    refine ⟨by omega, steps_fit R p r d ?_⟩
    unfold inside at h0
    exact outer_box _ _ _ _ _ h0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine ⟨Icc (-4*(n:ℤ)) (-1), by rw [Int.card_Icc]; omega, ?_⟩
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    refine ⟨by omega, steps_fit R p r d ?_⟩
    dsimp only
    unfold inside at h0 ⊢
    omega

theorem outer_bad {R e t n : ℕ} {E : Finset Pt} {p : Pt}
    (hp : p ∈ E) (h : inBox R p) (ht : t ≤ n) (hn : 12*n ≤ R)
    (hout : ¬ Interior R e p) (hbad : ¬Good R t E p) :
    ∃ i j : Dir, through i p ∈ heavy E n ∧ through j p ∈ fringe R e ∧ i ≠ j := by
  obtain ⟨r, hr⟩ := choose_face hout
  obtain ⟨D, hc, hf⟩ := face_trials h hr hn
  obtain ⟨i, hi⟩ := failure (n := n) hp hbad r D (by omega) hf
  refine ⟨lineDir r i, third r, hi, ?_, excluded_dir r i⟩
  have hh := rot_inside R p r h
  apply near_fringe
  · unfold inside at hh
    omega
  · rcases hr with hh' | hh'
    · exact Or.inl hh'.2.2
    · exact Or.inr hh'.2.2

#print axioms inner_fit
#print axioms inner_bad
#print axioms choose_face
#print axioms face_trials
#print axioms outer_bad
end OrchardAudit86.Hole
