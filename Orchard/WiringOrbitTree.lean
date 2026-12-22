import Orchard.WiringKernelProof

/-!
# Verifying the three-sector composition by splitting candidate sets

A route includes the final flip of each pair, so that three routes
must compose to full reversal. At a node of the proof tree the next
digit selects one argument i of this identity. For every possible
R(i) = k and Q(k) = j, restrict the three candidate masks by these
two equalities and P(j) = 15−i. A zero mask closes that branch.
The tree supplies only the splitting positions. All nonempty branches
are recursively checked in the kernel.
-/

namespace Orchard.Wiring.Orbit

def route (terms : Nat → Nat) (r i : Nat) : Nat := digit (terms r) (i ^^^ 1)

def covers (terms : Nat → Nat) (mask : Nat → Nat → Nat) (r : Nat) : Bool :=
  all (fun i => (mask i (route terms r i)).testBit r) 16

def fullMask : Nat := 2^ends-1

/-- Zero means that a required branch could not be closed. -/
def audit (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, tape => tape
  | n+1, tape => if tape = 0 then 0 else audit f n (f n tape)

def close (mask : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | depth+1, P, Q, R, tape =>
    let i := tape % 16
    audit (fun k more =>
      let r := R &&& mask i k
      if r = 0 then more else
        audit (fun j rest =>
          let p := P &&& mask j (15-i)
          let q := Q &&& mask k j
          if p = 0 ∨ q = 0 then rest else close mask depth p q r rest) 16 more)
      16 (tape / 16)

variable {terms : Nat → Nat} {mask : Nat → Nat → Nat}
  {p q r i n d x : Nat}

theorem audit_zero (f : Nat → Nat → Nat) (n : Nat) : audit f n 0 = 0 := by
  cases n <;> simp [audit]

theorem audit_failure {f : Nat → Nat → Nat} (hi : i < n)
    (h : ∀ z, f i z = 0) (z : Nat) : audit f n z = 0 := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rw [audit]
    split
    · rfl
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|he
    · subst n
      rw [h,audit_zero]
    exact ih he _

theorem set_ne (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem close_failure (hm : Block (covers terms mask) 0 ends)
    (hp : p < ends) (hq : q < ends) (hr : r < ends)
    (he : ∀ i < 16, route terms p (route terms q (route terms r i)) = 15-i)
    (P Q R tape : Nat)
    (hP : P.testBit p = true) (hQ : Q.testBit q = true) (hR : R.testBit r = true) :
    close mask d P Q R tape = 0 := by
  have keep (D a b : Nat) (ha : a < ends) (hb : b < 16) (hD : D.testBit a = true) :
      (D &&& mask b (route terms a b)).testBit a = true := by
    rw [Nat.testBit_and,hD]
    exact all_true (hm a (Nat.zero_le _) ha) hb
  induction d generalizing P Q R tape with
  | zero => rfl
  | succ d ih =>
    let i := tape % 16
    let k := route terms r i
    let j := route terms q k
    have hi : i < 16 := Nat.mod_lt _ (by decide)
    have hk : k < 16 := digit_lt _ _
    have hj : j < 16 := digit_lt _ _
    have hr' := keep R _ _ hr hi hR
    have hq' := keep Q _ _ hq hk hQ
    have hp' := keep P _ _ hp hj hP
    rw [show route terms p j = 15-i from he i hi] at hp'
    rw [close]
    apply audit_failure hk
    intro more
    rw [ite_eq_right (set_ne hr')]
    apply audit_failure hj
    intro rest
    rw [ite_eq_right (not_or.mpr ⟨set_ne hp',set_ne hq'⟩)]
    exact ih _ _ _ _ hp' hq' hr'

def Free (terms : Nat → Nat) : Prop :=
  ∀ p < ends, ∀ q < ends, ∀ r < ends,
    ¬ ∀ i < 16, route terms p (route terms q (route terms r i)) = 15-i

theorem free_of_check (hm : Block (covers terms mask) 0 ends) {tape : Nat}
    (h : close mask d fullMask fullMask fullMask tape ≠ 0) :
    Free terms := by
  have hu (i : Nat) (hi : i < ends) : fullMask.testBit i = true := by
    simp [fullMask,Nat.testBit_two_pow_sub_one,hi]
  intro p hp q hq r hr he
  exact h (close_failure hm hp hq hr he _ _ _ _ (hu _ hp) (hu _ hq) (hu _ hr))

end Orchard.Wiring.Orbit

#print axioms Orchard.Wiring.Orbit.free_of_check
