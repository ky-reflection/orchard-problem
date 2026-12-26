import research.phase86.Hole
import Mathlib.Data.Nat.Find
/-! First crossing and actual occupied points in the adaptive hexagon. -/
open Finset
namespace OrchardAudit86.Hole
open scoped Classical

/-- A box about the origin in the sum-zero lattice. -/
noncomputable def box (R : ℕ) : Finset Pt :=
  ((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (Icc (-(R:ℤ)) (R:ℤ))).filter (inBox R)

theorem mem_box {p : Pt} {R : ℕ} : p ∈ box R ↔ inBox R p := by
  simp only [box, mem_filter, mem_product, mem_Icc, inBox, inside]
  omega

theorem box_mono {r R : ℕ} (h : r ≤ R) : box r ⊆ box R := by
  intro p hp
  rw [mem_box] at hp ⊢
  unfold inBox inside at *
  omega

theorem box_lower (R : ℕ) : (R+1)^2 ≤ (box R).card := by
  let I := Icc (0 : ℤ) (R:ℤ)
  have hi : I.card = R+1 := by rw [Int.card_Icc]; omega
  rw [sq, ← hi, ← card_product]
  apply card_le_card_of_injOn (fun p : Pt => (p.1, -p.2))
  · intro p hp
    obtain ⟨h, h'⟩ := mem_product.mp hp
    rw [mem_Icc] at h h'
    apply mem_box.mpr
    simp only [inBox, inside]
    omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (neg_injective h.2)

theorem box_upper (R : ℕ) : (box R).card ≤ (2*R+1)^2 := by
  apply le_trans (card_filter_le _ _)
  rw [card_product, Int.card_Icc, sq]
  have he : ((R:ℤ)+1- -(R:ℤ)).toNat = 2*R+1 := by omega
  rw [he]

/-- A deliberately coarse shell constant suffices for the first crossing. -/
theorem shell_upper (r : ℕ) :
    (box (r+1) \ box r).card ≤ 216*(r+1) := by
  let K := axes ×ˢ Icc (-((r+1:ℕ):ℤ)) ((r+1:ℕ):ℤ)
  have hl : K.card ≤ 18*(r+1) := by
    dsimp only [K]
    rw [card_product, axes_count, Int.card_Icc]
    omega
  apply le_trans _ (show (fringe (r+1) 1).card*K.card ≤ 216*(r+1) from
    (Nat.mul_le_mul (fringe_count _ _) hl).trans (by omega))
  apply cross_count
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  have hw : ¬ Interior (r+1) 1 p := by
    intro hi
    apply hb
    rw [mem_box]
    unfold Interior inside at hi
    unfold inBox inside
    omega
  obtain ⟨u,hu⟩ := choose_face hw
  have hv := rot_inside _ p u (mem_box.mp ha)
  refine ⟨third u, first u, near_fringe _ _ _ _ ?_ ?_, ?_, ?_⟩
  · unfold inside at hv
    omega
  · rcases hu with h|h
    · exact Or.inl h.2.2
    · exact Or.inr h.2.2
  · apply mem_product.mpr
    refine ⟨mem_axes _, mem_Icc.mpr ?_⟩
    simp only [through]
    unfold inside at hv
    omega
  · cases u <;> decide

noncomputable def missing (T : Finset Pt) (r : ℕ) : Finset Pt := box r \ T

theorem missing_step (T : Finset Pt) (r : ℕ) :
    (missing T (r+1)).card ≤ (missing T r).card + 216*(r+1) := by
  have hs : missing T (r+1) ⊆ missing T r ∪ (box (r+1) \ box r) := by
    intro p hp
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    apply mem_union.mpr
    by_cases hh : p ∈ box r
    · exact .inl (mem_sdiff.mpr ⟨hh, hn⟩)
    · exact .inr (mem_sdiff.mpr ⟨h, hh⟩)
  exact (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (shell_upper r) _))

def Cross (T : Finset Pt) (R : ℕ) := 0 < R ∧ R^2 ≤ 10^20 * (missing T R).card

theorem some_cross (T : Finset Pt) : ∃ R, Cross T R := by
  let R := T.card+1
  have hl := box_lower R
  have hu : (box R).card ≤ (missing T R).card + T.card := by
    have hs : box R ⊆ missing T R ∪ T := by
      intro p hp
      apply mem_union.mpr
      by_cases h : p ∈ T
      · exact .inr h
      · exact .inl (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  refine ⟨R, by unfold R; omega, ?_⟩
  have : R^2 ≤ (missing T R).card := by
    have hr : R = T.card+1 := rfl
    nlinarith only [hl, hu, hr, Nat.zero_le T.card]
  norm_num
  omega

theorem first_cross (T : Finset Pt) (h : ℕ) (ht : box h ⊆ T) :
    ∃ R, h < R ∧ Cross T R ∧ (∀ r < R, ¬ Cross T r) := by
  let R := Nat.find (some_cross T)
  have hs : Cross T R := Nat.find_spec (some_cross T)
  refine ⟨R, ?_, hs, fun _ hr => Nat.find_min (some_cross T) hr⟩
  by_contra! he
  have h0 : missing T R = ∅ := sdiff_eq_empty_iff_subset.mpr ((box_mono he).trans ht)
  unfold Cross at hs
  rw [h0, card_empty, mul_zero] at hs
  have hp : 0 < R^2 := Nat.pow_pos hs.1
  omega

theorem first_sparse {T : Finset Pt} {R : ℕ} (hr : 10^23 ≤ R)
    (hm : ∀ r < R, ¬ Cross T r) :
    10^20 * (missing T R).card ≤ 2*R^2 := by
  cases R with
  | zero => norm_num at hr
  | succ r =>
    have h := hm r (by omega)
    have hx : 10^20 * (missing T r).card ≤ r^2 := by
      unfold Cross at h
      norm_num at hr
      omega
    have hu := Nat.mul_le_mul_left (10^20) (missing_step T r)
    have hb := Nat.mul_le_mul_right (r+1) hr
    nlinarith only [hx, hu, hb, Nat.zero_le r]


/-- Reading a lattice position in a cyclic coordinate order recovers the
three formulas in (3) without any additional frame convention. -/
theorem read_step (p : Pt) (r : Rot) (d : ℤ) :
    let x := coord (first r) p
    let y := coord (second r) p
    let read := fun q => (coord (first r) q, coord (second r) q)
    read (step p r .A d) = (x-d,y) ∧
    read (step p r .B d) = (x,y-d) ∧
    read (step p r .C d) = (x-d,y-d) := by
  cases r <;> simp [step, place, first, second, coord] <;> ring_nf <;> simp

/-- A true first-crossing theorem with the occupied finite set as input.
No hypotheses on how the first holes, orientations, or lines are chosen. -/
theorem first_reflection (T : Finset Pt) (h : ℕ) (hh : 10^23 ≤ h) (ht : box h ⊆ T) :
    ∃ (R : ℕ) (S : Finset Pt), h < R ∧ Cross T R ∧
      (∀ r < R, ¬Cross T r) ∧ 10^20 * (missing T R).card ≤ 2*R^2 ∧
      S ⊆ missing T R ∧ (missing T R).card ≤ 2*S.card ∧ R^2 ≤ 2*10^20*S.card ∧
      ∀ p ∈ S, ∃ (r : Rot) (D : Finset ℤ), R ≤ 20000000*D.card ∧
        ∀ d ∈ D, d ≠ 0 ∧ ∀ i : Role, step p r i d ∈ box R ∩ T := by
  obtain ⟨R,hR,hc,hm⟩ := first_cross T h ht
  have hlarge : 10^23 ≤ R := hh.trans hR.le
  have hsmall : 10^7 ≤ R := (by norm_num : (10:ℕ)^7 ≤ 10^23).trans hlarge
  have hs := first_sparse hlarge hm
  obtain ⟨S,hS,hsz,hg⟩ := reflection R (missing T R) hsmall hs
    (fun _ hp => mem_box.mp (mem_sdiff.mp hp).1)
  refine ⟨R,S,hR,hc,hm,hs,hS,hsz,?_,?_⟩
  · exact hc.2.trans ((Nat.mul_le_mul_left _ hsz).trans_eq (by ring))
  intro p hp
  obtain ⟨r,D,hd,hf⟩ := hg p hp
  refine ⟨r,D,?_,?_⟩
  · norm_num at hd hsmall
    omega
  intro d hd'
  obtain ⟨hne,hw⟩ := hf d hd'
  refine ⟨hne, fun i => ?_⟩
  obtain ⟨hb,hn⟩ := hw i
  refine mem_inter.mpr ⟨mem_box.mpr hb, ?_⟩
  by_contra ha
  exact hn (mem_sdiff.mpr ⟨mem_box.mpr hb, ha⟩)

#print axioms read_step
#print axioms first_reflection
#print axioms mem_box
#print axioms box_mono
#print axioms box_lower
#print axioms box_upper
#print axioms shell_upper
#print axioms missing_step
#print axioms some_cross
#print axioms first_cross
#print axioms first_sparse
end OrchardAudit86.Hole
