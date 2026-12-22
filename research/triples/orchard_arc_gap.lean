import Std

/- Six successive directions in a pencil. The folding coordinate on a
   real circle is the smaller of x and 1-x. The centre and the step are
   allowed to be arbitrary in an ordered ring, including irrational. -/
namespace OrchardArcGap
open Lean.Grind
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 3000000

structure Mark (K : Type) where
  x : K
  d : K

def Fold (p : Mark K) :=
  0 ≤ p.x ∧ p.x < 1 ∧ 0 ≤ p.d ∧ 2*p.d ≤ 1 ∧ (p.x = p.d ∨ p.x+p.d = 1)

def Move (h : K) (p q : Mark K) := q.x = p.x+h ∨ q.x+1 = p.x+h

variable {h : K} {p q r s u v : Mark K}

theorem near (a : Fold p) (b : Fold q) (e : Move h p q) (l : 0 < h) :
    p.d ≤ q.d+h ∧ q.d ≤ p.d+h := by
  unfold Fold at *
  unfold Move at e
  grind

theorem middle (a : Fold p) (b : Fold q) (c : Fold r)
    (e : Move h p q) (f : Move h q r) (l : 0 < h) (t : 2*h < 1)
    (i : p.d < q.d) (j : q.d < r.d) :
    q.x = q.d ∧ h < 2*q.x ∧ 2*q.x+h < 1 := by
  unfold Fold at *
  unfold Move at e f
  grind

theorem span (a : Fold p) (b : Fold q) (c : Fold r)
    (e : Move h p q) (f : Move h q r) (l : 0 < h) (t : 3*h < 1)
    (i : p.d < q.d) (j : q.d < r.d) :
    p.d+h < r.d := by
  have m := middle a b c e f l (by grind) i j
  unfold Fold at *
  unfold Move at e f
  grind

theorem four (a : Fold p) (b : Fold q) (c : Fold r) (d : Fold s)
    (e : Move h p q) (f : Move h q r) (g : Move h r s)
    (l : 0 < h) (t : 2*h < 1)
    (i : p.d < q.d) (j : q.d < r.d) (k : r.d < s.d) :
    p.d+h < s.d := by
  have m := middle a b c e f l t i j
  have n := middle b c d f g l t j k
  unfold Move at f
  grind

/-- A cut of the order interval after three terms puts the second
    middle point below the first one. Its phase then forces 3h < 1.
    But the first three terms alone span more than the drop at the cut. -/
theorem halves (a : Fold p) (b : Fold q) (c : Fold r)
    (d : Fold s) (e : Fold u) (f : Fold v)
    (pq : Move h p q) (qr : Move h q r) (rs : Move h r s)
    (su : Move h s u) (uv : Move h u v) (l : 0 < h) (t : 2*h < 1)
    (i : p.d < q.d) (j : q.d < r.d) (k : s.d < u.d)
    (m : u.d < v.d) (n : v.d < p.d) : False := by
  have x := middle a b c pq qr l t i j
  have y := middle d e f su uv l t k m
  have lt : 3*h < 1 := by
    have : u.x < q.x := by grind
    unfold Move at qr rs su
    grind
  have := span a b c pq qr l lt i j
  have := near c d rs l
  grind

def Cyclic (a b c d e f : K) :=
  (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f) ∨
  (b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<a) ∨
  (c<d ∧ d<e ∧ e<f ∧ f<a ∧ a<b) ∨
  (d<e ∧ e<f ∧ f<a ∧ a<b ∧ b<c) ∨
  (e<f ∧ f<a ∧ a<b ∧ b<c ∧ c<d) ∨
  (f<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e)

/-- Orient the pencil in the order of its folded coordinate. Six
    consecutive columns cannot traverse the outside gap. -/
theorem no_wrap (a : Fold p) (b : Fold q) (c : Fold r)
    (d : Fold s) (e : Fold u) (f : Fold v)
    (pq : Move h p q) (qr : Move h q r) (rs : Move h r s)
    (su : Move h s u) (uv : Move h u v) (l : 0 < h) (t : 2*h < 1)
    (cyc : Cyclic p.d q.d r.d s.d u.d v.d) :
    p.d < q.d ∧ q.d < r.d ∧ r.d < s.d ∧ s.d < u.d ∧ u.d < v.d := by
  rcases cyc with z | ⟨i,j,k,m,n⟩ | ⟨i,j,k,m,n⟩ | ⟨i,j,k,m,n⟩ |
    ⟨i,j,k,m,n⟩ | ⟨i,j,k,m,n⟩
  · exact z
  · have := four b c d e qr rs su l t i j k
    have := near a b pq l
    grind
  · have := four c d e f rs su uv l t i j k
    have := near b c qr l
    grind
  · exact (halves a b c d e f pq qr rs su uv l t m n i j k).elim
  · have := four a b c d pq qr rs l t k m n
    have := near d e su l
    grind
  · have := four a b c d pq qr rs l t j k m
    have := near e f uv l
    grind

/-- Both adjacent points at distance h exist. One empty arc is enough
    to read the absolute step from the two nearest-neighbour gaps. -/
theorem same {a b k : K}
    (ha : a ≤ h) (hb : b ≤ h) (hh : a=h ∨ b=h)
    (ka : a ≤ k) (kb : b ≤ k) (hk : a=k ∨ b=k) : h=k := by grind

end OrchardArcGap
#print axioms OrchardArcGap.no_wrap
#print axioms OrchardArcGap.same
