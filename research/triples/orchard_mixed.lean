import triples.orchard_mesh_boxes

/- The two cut systems need not have the same path counts. All averages
   below are first added in integers and only then divided. -/
namespace OrchardMesh
open OrchardRange
set_option maxHeartbeats 8000000

/-- Mixed exact triples pay two directed cross pairs in each part.
    jI and jO are chain counts, v counts pure O end incidences, b the
    exceptional common ends. The other curves all have positive excess. -/
theorem mixed_eighteen (t jI jO v b Y P O e : Int)
    (hi : 2*t ≤ 42*jI) (ho : 2*t ≤ 7*jO+v+b) (hb : 0 ≤ b)
    (hp : 0 ≤ P) (hv : 6*v ≤ 4*(O-P))
    (he : e ≤ 6*t+Y+P-6*b-18*(jI+jO)) :
    7*e ≤ 7*Y+12*O := by omega

/-- In the mixed comparison at a different price, the nonnegative
    reserve R is a multiple of the slack at 18. -/
theorem mix_factor (w j q R L : Int)
    (hj : 0 ≤ j) (hw : 0 ≤ w) (hq : 1800 ≤ q) (hR : 0 ≤ R)
    (h : (100*w-q*j)*L ≤ 100*R*(5*w+174*j)) :
    max 0 (100*w-q*j) * L ≤ 100*R*(12*(w+4*j)-7*max 0 (w-18*j)) := by
  by_cases hv : 0 < 100*w-q*j
  · have hp := Int.mul_le_mul_of_nonneg_right hq hj
    rw [show max 0 (100*w-q*j) = 100*w-q*j by omega,
        show max 0 (w-18*j) = w-18*j by omega,
        show 12*(w+4*j)-7*(w-18*j) = 5*w+174*j by omega]
    exact h
  · rw [show max 0 (100*w-q*j) = 0 by omega, Int.zero_mul]
    exact Int.mul_nonneg (by omega) (by omega)

theorem reserve_mean (L R p₁ p₂ B₁ B₂ e₁ e₂ Z H : Int)
    (hl : 0 < L) (he : L = 12*Z-7*H) (hr : 0 ≤ R)
    (hb : 7*(2*H-e₁-e₂) ≤ 12*(2*Z-B₁-B₂))
    (h₁ : p₁*L ≤ 100*R*(12*B₁-7*e₁)) (h₂ : p₂*L ≤ 100*R*(12*B₂-7*e₂)) :
    p₁+p₂ ≤ 200*R := by
  have ha := Int.mul_le_mul_of_nonneg_left
    (show (12*B₁-7*e₁)+(12*B₂-7*e₂) ≤ 2*L by omega)
    (show 0 ≤ 100*R by omega)
  have ha' : 100*R*((12*B₁-7*e₁)+(12*B₂-7*e₂)) =
      100*R*(12*B₁-7*e₁)+100*R*(12*B₂-7*e₂) := by grind
  apply Classical.byContradiction
  intro hn
  have hh := Int.mul_lt_mul_of_pos_left (show 200*R < p₁+p₂ by omega) hl
  rw [show L*(200*R) = 100*R*(2*L) by grind,
      show L*(p₁+p₂) = p₁*L+p₂*L by grind] at hh
  omega

theorem first_shift (q : Int) (hq : 1800 ≤ q) :
    200*(268*268-45*268+266)-q*(19*268-142) ≤
    200*(267*267-45*267+266)-q*(19*267-142)+2*(8800+19*q) := by omega

/-- Data at a single cut. g is the total positive excess at 18.
    J is its actual price-eight bill. B=M'+4j on the largest curve,
    taken as zero if M' vanishes. Y counts pure I recognitions on the
    other curves, O counts all pure O directions, v denotes nu. -/
def Cut (n a g J : Int) : Prop :=
  let k := n-a
  ∃ B e Y O S v b L : Int, 21*e ≤ 16*B ∧ 7*(g-e) ≤ 7*Y+12*O ∧
    B+Y+O ≤ Z n a ∧ Y ≤ v ∧ 0 ≤ v ∧ k*(a-k+1)+O ≤ S ∧
    40*a*k+45*S+360*b+36*v ≤ 45*J ∧ a*(a-1) ≤ L+S ∧
    15*L ≤ (9*a+51)*b+45*v

theorem one_cut (n a g J : Int) (ha : 154 ≤ a) (hc : Cut n a g J) :
    (21*g-16*Z n a)*den a ≤
      20*spare n a+180*(9*a+51)*(J-J8 n) := by
  obtain ⟨B,e,Y,O,S,v,b,L,he,hG,hZ,hY,hv,hS,hJ,hL,hM⟩ := hc
  let k := n-a
  let w := 9*a+51
  have hw : 1000 ≤ w := by unfold w; omega
  have hd : 0 ≤ den a := by unfold den; omega
  have hu := Int.mul_le_mul_of_nonneg_right
    (show 21*g-16*Z n a ≤ 5*v+20*O by omega) hd
  have h₁ := Int.mul_nonneg (show 0 ≤ w by omega)
    (show 0 ≤ 45*J-(40*a*k+45*S+360*b+36*v) by unfold k; omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ 99*w-59400 by omega) hv
  have h₃ := Int.mul_nonneg hd (show 0 ≤ S-(k*(a-k+1)+O) by unfold k; omega)
  have eq : 20*spare n a+180*(9*a+51)*(J-J8 n)-(5*v+20*O)*den a =
      4*(w*(45*J-(40*a*k+45*S+360*b+36*v))) + (99*w-59400)*v +
      20*(den a*(S-(k*(a-k+1)+O))) + 1440*((9*a+51)*b+45*v-15*L) +
      21600*(L+S-a*(a-1)) := by unfold spare den w k; dsimp; grind
  omega

def DirectInput (n a : Int) : Prop :=
  ∃ g g' J J' : Int, Cut n a g J ∧ Cut n a g' J' ∧
    2*H18 n ≤ g+g' ∧ J+J' ≤ 2*J8 n

theorem direct_exclusion (n a : Int) (hn : 267 ≤ n) (hu : n ≤ 269)
    (hl : 154 ≤ a) (ha : a ≤ 160) : ¬ DirectInput n a := by
  rintro ⟨g,g',J,J',hc,hc',hg,hJ⟩
  have h₁ := one_cut n a g J hl hc
  have h₂ := one_cut n a g' J' hl hc'
  have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp (direct_info n a hn hu hl ha)).1
  have h₃ := Int.mul_nonneg (show 0 ≤ 180*(9*a+51) by omega)
    (show 0 ≤ 2*J8 n-(J+J') by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ g+g'-2*H18 n by omega)
    (show 0 ≤ den a by unfold den; omega)
  have he : 180*(9*a+51)*(2*J8 n-(J+J')) =
      -(180*(9*a+51)*(J-J8 n) + 180*(9*a+51)*(J'-J8 n)) := by grind
  have he' : (21*g-16*Z n a)*den a+(21*g'-16*Z n a)*den a =
      2*((21*H18 n-16*Z n a)*den a)+21*((g+g'-2*H18 n)*den a) := by grind
  omega

#print axioms OrchardMesh.mixed_eighteen
#print axioms OrchardMesh.mix_factor
#print axioms OrchardMesh.reserve_mean
#print axioms OrchardMesh.first_shift
#print axioms OrchardMesh.direct_exclusion
end OrchardMesh
