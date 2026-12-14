import Orchard.Chart
import Orchard.Lines

/-!
# Chords through a fixed point and a projective completion

The common completion may lie at infinity. Its direction from the given
affine point determines one ordinary affine line without dividing by
the last homogeneous coordinate.
-/

noncomputable section

namespace Orchard.Homogeneous

variable {E p q r s : Point} {H : Homogeneous} {l : Set Point}

theorem lift_valid (p : Point) : (lift p).Valid := Or.inr (Or.inr one_ne_zero)

theorem lift_proportional_iff : Proportional (lift p) (lift q) ↔ p = q := by
  constructor
  · rintro ⟨c,_,h⟩
    have hz : c = 1 := by simpa [lift, scale] using congrArg Homogeneous.z h.symm
    subst c
    exact Prod.ext (by simpa [lift, scale] using congrArg Homogeneous.x h)
      (by simpa [lift, scale] using congrArg Homogeneous.y h)
  · rintro rfl
    exact ⟨1,one_ne_zero,by simp [lift, scale]⟩

/-- The affine vector from E to this point is the first two coordinates
    of H minus H.z times the coordinates of E. -/
def chordPoint (E : Point) (H : Homogeneous) : Point :=
  (E.1 + (H.x - H.z*E.1), E.2 + (H.y - H.z*E.2))

def chord (E : Point) (H : Homogeneous) : Set Point := line E (chordPoint E H)

theorem chordPoint_ne (hv : H.Valid) (hne : ¬ H.Proportional (lift E)) :
    E ≠ chordPoint E H := by
  intro he
  have hx : H.x - H.z*E.1 = 0 := add_left_cancel
    ((congrArg Prod.fst he.symm).trans (add_zero E.1).symm)
  have hy : H.y - H.z*E.2 = 0 := add_left_cancel
    ((congrArg Prod.snd he.symm).trans (add_zero E.2).symm)
  have hz : H.z ≠ 0 := by
    intro e
    rw [e,zero_mul,sub_zero] at hx hy
    exact ((hv.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy)) e
  exact hne ⟨H.z,hz,ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy) (mul_one _).symm⟩

theorem chord_isLine (hv : H.Valid) (hne : ¬ H.Proportional (lift E)) :
    IsLine (chord E H) :=
  ⟨_,_,chordPoint_ne hv hne,rfl⟩

theorem chordPoint_mem_iff (he : E ∈ line p q) :
    chordPoint E H ∈ line p q ↔ det (lift p) (lift q) H = 0 := by
  rw [mem_line, Collinear, ← sub_eq_zero] at he ⊢
  have h : (q.1-p.1) * ((chordPoint E H).2-p.2) -
      (q.2-p.2) * ((chordPoint E H).1-p.1) = det (lift p) (lift q) H := by
    dsimp only [chordPoint, det, lift]
    linear_combination (1-H.z)*he
  rw [h]

theorem chord_eq (hv : H.Valid) (hne : ¬ H.Proportional (lift E))
    (hpq : p ≠ q) (he : E ∈ line p q) (h : det (lift p) (lift q) H = 0) :
    line p q = chord E H :=
  line_unique ⟨p,q,hpq,rfl⟩ he ((chordPoint_mem_iff he).mpr h) (chordPoint_ne hv hne)

theorem chord_unique (hv : H.Valid) (hne : ¬ H.Proportional (lift E))
    (hpq : p ≠ q) (hrs : r ≠ s) (he : E ∈ line p q) (he' : E ∈ line r s)
    (h : det (lift p) (lift q) H = 0) (h' : det (lift r) (lift s) H = 0) :
    line p q = line r s :=
  (chord_eq hv hne hpq he h).trans (chord_eq hv hne hrs he' h').symm

/-- A determined line with any two distinct witnesses and this
    completion is already the chosen chord. -/
theorem eq_chord (hv : H.Valid) (hne : ¬ H.Proportional (lift E)) (hl : IsLine l)
    (he : E ∈ l) (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q)
    (h : det (lift p) (lift q) H = 0) :
    l = chord E H := by
  rw [line_unique hl hp hq hpq] at he ⊢
  exact chord_eq hv hne hpq he h

end Orchard.Homogeneous

#print axioms Orchard.Homogeneous.lift_proportional_iff
#print axioms Orchard.Homogeneous.chord_isLine
#print axioms Orchard.Homogeneous.chord_unique
#print axioms Orchard.Homogeneous.eq_chord
