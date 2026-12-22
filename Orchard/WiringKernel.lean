import Std

/-!
# Packed sixteen-wire orbit checker

The low 64 bits of a row store sixteen labels, four bits per label.
Seven 14-bit successor indices and a 10-bit terminal index follow.
Only the edges selected by the local rule have to be checked.
All entries and all shifts are natural numbers.
-/

namespace Orchard.Wiring.Orbit

def count := 11062
def ends := 942

def all (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && all p n

def state (rows : Nat → Nat) (i : Nat) := rows i % 0x10000000000000000
def digit (v i : Nat) := (v / 16^i) % 16
def column (v i : Nat) := digit v i / 2
def next (rows : Nat → Nat) (i j : Nat) := (rows i >>> (64+14*j)) % 16384
def index (rows : Nat → Nat) (i : Nat) := (rows i >>> 162) % 1024

def exchange (v w k d : Nat) : Bool :=
  w / 16^(k+d) == v / 16^(k+d) && w % 16^k == v % 16^k &&
  digit w k == digit v (k+d-1) && digit w (k+d-1) == digit v k &&
  (d == 2 || digit w (k+1) == digit v (k+1))

def checkMove (rows : Nat → Nat) (i j k d : Nat) : Bool :=
  let r := next rows i j
  r < count && exchange (state rows i) (state rows r) k d

def checkWindow (rows : Nat → Nat) (i j : Nat) : Bool :=
  let v := state rows i
  let a := column v (2*j)
  let b := column v (2*j+1)
  let c := column v (2*j+2)
  let z := column v (2*j+3)
  if b < c then
    if a < b then
      if ¬c < z ∧ a < z then checkMove rows i j (2*j) 3 else true
    else if c < z then
      if a < z then checkMove rows i j (2*j+1) 3 else true
    else if a < c ∧ b < z then checkMove rows i j (2*j+1) 2 else true
  else true

def complete (v : Nat) : Bool :=
  all (fun j => column v (2*j) < column v (2*j+1)) 8

def checkNode (rows terms : Nat → Nat) (i : Nat) : Bool :=
  all (checkWindow rows i) 7 &&
    (if complete (state rows i) then
       index rows i < ends && terms (index rows i) == state rows i
     else true)

def start := 0xfedcba9876543210

end Orchard.Wiring.Orbit
