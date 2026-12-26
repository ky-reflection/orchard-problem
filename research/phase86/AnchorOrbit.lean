import research.phase86.AnchorIdentity
import research.phase86.APGeoFrame

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep
namespace Track

def orbit (f : Track) : Set Point := {p | ∃ i : ℤ, f.At i p}
def flip (f : Track) : Track := ⟨-f.u,-f.v,-f.w,f.x,f.y,f.z⟩

theorem flip_at (f : Track) (i : ℤ) (p : Point) :
    f.flip.At i p ↔ f.At (-i) p := by
  simp [flip,At]

theorem flip_orbit (f : Track) : f.flip.orbit = f.orbit := by
  ext p
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨-i,(flip_at _ _ _).mp hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨-i,(flip_at _ _ _).mpr (by rw [neg_neg]; exact hi)⟩

theorem three_values (a b c d t l q r : ℝ)
    (h₁ : l*(c*(t-1)+d)=a*(t-1)+b)
    (h₂ : q*(c*t+d)=a*t+b)
    (h₃ : r*(c*(t+1)+d)=a*(t+1)+b) :
    (r-l)*c = (2*q-l-r)*(c*t+d) := by
  linear_combination h₁ - 2*h₂ + h₃

theorem weight_lock (a b c d t a' b' c' d' t' l q r : ℝ)
    (h₁ : l*(c*(t-1)+d)=a*(t-1)+b)
    (h₂ : q*(c*t+d)=a*t+b)
    (h₃ : r*(c*(t+1)+d)=a*(t+1)+b)
    (g₁ : l*(c'*(t'-1)+d')=a'*(t'-1)+b')
    (g₂ : q*(c'*t'+d')=a'*t'+b')
    (g₃ : r*(c'*(t'+1)+d')=a'*(t'+1)+b')
    (ne : l ≠ r) : c*(c'*t'+d') = c'*(c*t+d) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  have e := three_values _ _ _ _ _ _ _ _ h₁ h₂ h₃
  have f := three_values _ _ _ _ _ _ _ _ g₁ g₂ g₃
  linear_combination (c'*t'+d')*e - (c*t+d)*f

theorem translate (a b c d t a' b' c' d' t' q r k : ℝ)
    (h₂ : q*(c*t+d)=a*t+b)
    (h₃ : r*(c*(t+1)+d)=a*(t+1)+b)
    (g₂ : q*(c'*t'+d')=a'*t'+b')
    (g₃ : r*(c'*(t'+1)+d')=a'*(t'+1)+b')
    (e : c*(c'*t'+d') = c'*(c*t+d)) :
    (a*(t+k)+b)*(c'*t'+d') = (a'*(t'+k)+b')*(c*t+d) := by
  have ea : (a*t+b)*(c'*t'+d') = (a'*t'+b')*(c*t+d) := by
    linear_combination -(c'*t'+d')*h₂ + (c*t+d)*g₂
  have eb : (a*(t+1)+b)*(c'*t'+d') = (a'*(t'+1)+b')*(c*t+d) := by
    linear_combination -(c'*t'+d')*h₃ + (c*t+d)*g₃ + r*e
  linear_combination (1-k)*ea+k*eb

variable {f g : Track} {l q r u : Point} {i j : ℤ}

/-- Denominator and both numerators are transported simultaneously.
A slot at infinity on one row cannot be a finite point on the other. -/
theorem move (fl : f.At (i-1) l) (fq : f.At i q) (fr : f.At (i+1) r)
    (gl : g.At (j-1) l) (gq : g.At j q) (gr : g.At (j+1) r) (ne : l ≠ r)
    (k : ℤ) (h : f.At (i+k) u) : g.At (j+k) u := by
  unfold At at *
  push_cast at fl fr gl gr h ⊢
  have e : f.w*(g.w*j+g.z)=g.w*(f.w*i+f.z) := by
    by_cases eq : l.1 = r.1
    · exact weight_lock _ _ _ _ _ _ _ _ _ _ _ _ _ fl.2.2 fq.2.2 fr.2.2
        gl.2.2 gq.2.2 gr.2.2 (fun y => ne (Prod.ext eq y))
    exact weight_lock _ _ _ _ _ _ _ _ _ _ _ _ _ fl.2.1 fq.2.1 fr.2.1
      gl.2.1 gq.2.1 gr.2.1 eq
  have d : (f.w*(↑i+↑k)+f.z)*(g.w*j+g.z) = (g.w*(↑j+↑k)+g.z)*(f.w*i+f.z) := by
    linear_combination (k:ℝ)*e
  have dn := mul_ne_zero h.1 gq.1
  rw [d] at dn
  refine ⟨left_ne_zero_of_mul dn,?_,?_⟩
  · apply mul_right_cancel₀ fq.1
    rw [mul_assoc,← d,← mul_assoc,h.2.1]
    exact translate _ _ _ _ _ _ _ _ _ _ _ _ _ fq.2.1 fr.2.1 gq.2.1 gr.2.1 e
  · apply mul_right_cancel₀ fq.1
    rw [mul_assoc,← d,← mul_assoc,h.2.2]
    exact translate _ _ _ _ _ _ _ _ _ _ _ _ _ fq.2.2 fr.2.2 gq.2.2 gr.2.2 e

theorem orbit_eq (fl : f.At (i-1) l) (fq : f.At i q) (fr : f.At (i+1) r)
    (gl : g.At (j-1) l) (gq : g.At j q) (gr : g.At (j+1) r) (ne : l ≠ r) :
    f.orbit = g.orbit := by
  ext p
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨j+(k-i),move fl fq fr gl gq gr ne (k-i) (by rwa [show i+(k-i)=k by omega])⟩
  · rintro ⟨k,hk⟩
    exact ⟨i+(k-j),move gl gq gr fl fq fr ne (k-j) (by rwa [show j+(k-j)=k by omega])⟩

theorem orbit_eq_rev (fl : f.At (i-1) l) (fq : f.At i q) (fr : f.At (i+1) r)
    (gr : g.At (j-1) r) (gq : g.At j q) (gl : g.At (j+1) l) (ne : l ≠ r) :
    f.orbit = g.orbit := by
  rw [← g.flip_orbit]
  apply orbit_eq (j := -j) fl fq fr _ _ _ ne
  · rw [flip_at,show -(-j-1)=j+1 by omega]; exact gl
  · rw [flip_at,neg_neg]; exact gq
  · rw [flip_at,show -(-j+1)=j-1 by omega]; exact gr

#print axioms flip_at
#print axioms flip_orbit
#print axioms three_values
#print axioms weight_lock
#print axioms translate
#print axioms move
#print axioms orbit_eq
#print axioms orbit_eq_rev
end Track
end
end OrchardAudit86.Anchor
