import Std

/-!
# Seven-point separation checker

Each possible cut has six free bits. Bit six is fixed to true.
A branch chooses i < j < k among the six free positions and rules
out either the pattern 010 or the pattern 101. A leaf gives six or
eight signed edges. For every surviving cut it checks that at most
three eighths of their signed tests succeed.
-/

namespace Orchard.Separation

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

def bit (x i : Nat) : Bool := if i = 6 then true else x.testBit i

def permit (i j k : Nat) (b : Bool) (x : Nat) : Bool :=
  bit x i == b || bit x j != b || bit x k == b

def first (w : Nat) := w % 8
def second (w : Nat) := (w >>> 3) % 8
def third (w : Nat) := (w >>> 6) % 8
def edge (w j : Nat) := w >>> (7*j)

def valid (w : Nat) : Bool := first w < 7 && second w < 7 && first w != second w

def charge (x i j : Nat) (b : Bool) : Nat :=
  if (bit x i != bit x j) != b then 1 else 0

def score (w x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let e := edge w j
    score w x j + charge x (first e) (second e) (e.testBit 6)

def leaf (w n : Nat) (ok : Nat → Bool) : Bool :=
  every (fun j => valid (edge w j)) n &&
  every (fun x => !ok x || 8*score w x n ≤ 3*n) 64

def narrow (ok : Nat → Bool) (w : Nat) (b : Bool) (x : Nat) :=
  ok x && permit (first w) (second w) (third w) b x

/-- The low two bits choose a branch, a six-edge leaf or an eight-edge
leaf. A branch stores three three-bit indices and its second child. -/
def check (rows : Nat → Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | d+1, i, ok =>
    let r := rows i
    let w := r >>> 2
    if r%4 = 0 then
      first w < second w && second w < third w && third w < 6 &&
        check rows d (i+1) (narrow ok w false) &&
        check rows d (w >>> 9) (narrow ok w true)
    else leaf w (if r%4 = 1 then 6 else 8) ok

/-- Checked subtrees can be linked without reducing the entire tree in
a single kernel call. -/
structure Good (rows : Nat → Nat) (d i : Nat) (ok : Nat → Bool) : Prop where
  checked : check rows d i ok = true

theorem Good.join {rows : Nat → Nat} {d i : Nat} {ok : Nat → Bool} (w : Nat)
    (hb : rows i % 4 = 0 ∧ rows i >>> 2 = w ∧
      first w < second w ∧ second w < third w ∧ third w < 6)
    (lo : Good rows d (i+1) (narrow ok w false))
    (hi : Good rows d (w >>> 9) (narrow ok w true)) :
    Good rows (d+1) i ok := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hb
  constructor
  simp only [check,h₀,h₁,ite_true,decide_eq_true h₂,decide_eq_true h₃,decide_eq_true h₄,
    lo.checked,hi.checked,Bool.and_self]

end Orchard.Separation
