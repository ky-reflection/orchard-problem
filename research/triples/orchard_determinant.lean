import Std

namespace OrchardRange
set_option maxHeartbeats 6000000

/-- Here a, b, c are sines and x, y, z the corresponding cosines.
    The identity holds in any commutative ring under the three equations. -/
theorem cubic_determinant {R : Type} [Lean.Grind.CommRing R]
    (a b c x y z : R) (ha : x^2+a^2 = 1) (hb : y^2+b^2 = 1) (hc : z^2+c^2 = 1) :
    a*y*c^3 + b*z*a^3 + c*x*b^3 - b*x*c^3 - c*y*a^3 - a*z*b^3 =
      (a*y-b*x)*(a*z-c*x)*(b*z-c*y)*(a*y*z+b*x*z+c*x*y-a*b*c) := by
  grind

end OrchardRange
#print axioms OrchardRange.cubic_determinant
