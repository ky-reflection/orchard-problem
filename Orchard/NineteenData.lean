import Std

/-!
# Integer certificate for a 19-point orchard

Write `t³ = t² + 2t − 1`. Each coefficient triple represents `a + b t + c t²`.
The proof that these operations model real affine geometry is in
`Orchard.Nineteen`. This file checks only integers, labels and booleans.
-/

namespace Orchard.Nineteen

structure Coeff where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

namespace Coeff

def zero : Coeff := ⟨0, 0, 0⟩

def sub (x y : Coeff) : Coeff := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩

/-- Reduce the degree-three and degree-four terms using the monic cubic. -/
def mul (x y : Coeff) : Coeff :=
  let d := x.b * y.c + x.c * y.b
  let e := x.c * y.c
  ⟨x.a * y.a - d - e, x.a * y.b + x.b * y.a + 2*d + e,
    x.a * y.c + x.b * y.b + x.c * y.a + d + 3*e⟩

/-- First column of the adjugate of multiplication by `x`. -/
def adj (x : Coeff) : Coeff :=
  let u := x.a + 2*x.c
  let v := x.a + x.b + 3*x.c
  let w := 2*x.b + x.c
  let s := x.b + x.c
  ⟨u*v - w*s, w*x.c - x.b*v, x.b*s - u*x.c⟩

def norm (x : Coeff) : Int :=
  let y := x.adj
  x.a*y.a - x.c*y.b - (x.b + x.c)*y.c

end Coeff

/--
Affine form of the symmetric Burr–Grünbaum–Sloane configuration from
`docs/derivations.tex`, “Extensions of two classical configurations”.
For provenance, substitute `y = 3t` and use
`(84 X/(2X+4Y+Z), 84 Y/(2X+4Y+Z))` in the homogeneous list.
The argument takes the displayed affine coordinates directly, with no
division, normalization hypothesis or imported incidence assumption.
-/
def coords (i : Fin 19) : Coeff × Coeff :=
  match i.val with
  | 0  => (⟨0, 0, 0⟩, ⟨28, 0, 0⟩)
  | 1  => (⟨36, 12, -24⟩, ⟨12, -12, 12⟩)
  | 2  => (⟨36, -132, 72⟩, ⟨-48, 204, -96⟩)
  | 3  => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)
  | 4  => (⟨96, 36, -48⟩, ⟨-36, -12, 24⟩)
  | 5  => (⟨12, 12, -60⟩, ⟨12, 12, 24⟩)
  | 6  => (⟨84, 0, 0⟩, ⟨0, 0, 0⟩)
  | 7  => (⟨-12, -24, 12⟩, ⟨24, 12, 0⟩)
  | 8  => (⟨312, 60, -132⟩, ⟨-444, -108, 204⟩)
  | 9  => (⟨42, 0, 0⟩, ⟨0, 0, 0⟩)
  | 10 => (⟨24, -48, 12⟩, ⟨12, 24, -12⟩)
  | 11 => (⟨-120, 48, 12⟩, ⟨48, -36, 12⟩)
  | 12 => (⟨-42, 0, 0⟩, ⟨42, 0, 0⟩)
  | 13 => (⟨-24, 12, 12⟩, ⟨48, 0, -12⟩)
  | 14 => (⟨-12, 72, 60⟩, ⟨72, -96, -108⟩)
  | 15 => (⟨0, 0, 0⟩, ⟨21, 0, 0⟩)
  | 16 => (⟨-36, 12, 36⟩, ⟨24, -12, -12⟩)
  | 17 => (⟨-144, -60, 48⟩, ⟨108, 24, -36⟩)
  | _  => (⟨12, 0, 0⟩, ⟨12, 0, 0⟩)

def area (i j k : Fin 19) : Coeff :=
  let p := coords i
  let q := coords j
  let r := coords k
  ((q.1.sub p.1).mul (r.2.sub p.2)).sub ((q.2.sub p.2).mul (r.1.sub p.1))

private def arm (i j : Nat) : Bool :=
  i % 2 == 1 && i % 3 != 0 && (2*i+j) % 18 == 0

private def throughCenter (i j : Fin 19) : Bool :=
  arm i.val j.val || arm j.val i.val

/-- Zero sums modulo 18 and six triples through the additional point.
Repeated labels give a zero determinant too. -/
def marked (i j k : Fin 19) : Bool :=
  if i == j || j == k || i == k then true
  else if i.val == 18 then throughCenter j k
  else if j.val == 18 then throughCenter i k
  else if k.val == 18 then throughCenter i j
  else (i.val + j.val + k.val) % 18 == 0

set_option maxHeartbeats 5000000 in
/-- A nonzero norm excludes a zero determinant for every real root. -/
theorem area_checked : ∀ i j k : Fin 19,
    if marked i j k then area i j k = Coeff.zero else (area i j k).norm ≠ 0 := by
  decide +kernel

theorem separated : ∀ i j : Fin 19, i ≠ j → ∃ k, marked i j k = false := by
  decide +kernel

end Orchard.Nineteen
