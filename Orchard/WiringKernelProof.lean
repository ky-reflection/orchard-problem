import Orchard.WiringKernel

/-!
# Soundness of the packed table operations

Only the extraction identity below is needed to turn a verified
exchange of digits into a reversal of actual indexed wires.
-/

namespace Orchard.Wiring.Orbit

variable {n a b c i k d v w : Nat} {p : Nat → Bool}

theorem all_true (h : all p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|ht
    · exact he.symm ▸ h.1
    exact ih h.2 ht

theorem true_all (h : ∀ i < n, p i = true) : all p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [all,Bool.and_eq_true]
    exact ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

def Block (p : Nat → Bool) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → p i = true

theorem Block.of_check (h : all (fun i => p (a+i)) (b-a) = true) : Block p a b := by
  intro i hi hj
  have he := all_true h (show i-a < b-a by omega)
  simpa only [Nat.add_sub_of_le hi] using he

theorem Block.join (h : Block p a b) (g : Block p b c) : Block p a c := by
  intro i hi hj
  by_cases he : i < b
  · exact h i hi he
  exact g i (by omega) hj

theorem digit_lt (v i : Nat) : digit v i < 16 := Nat.mod_lt _ (by decide)

theorem digit_of_low (he : w % 16^k = v % 16^k) (hi : i < k) :
    digit w i = digit v i := by
  have hd : 16^i*16 ∣ 16^k := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow _ hi
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self v,
    ← Nat.mod_mod_of_dvd w hd,← Nat.mod_mod_of_dvd v hd,he]

theorem digit_of_high (he : w / 16^k = v / 16^k) (hi : k ≤ i) :
    digit w i = digit v i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [digit,digit,Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul v,he]

theorem digit_exchange (h : exchange v w k d = true) (hd : d = 2 ∨ d = 3) (i : Nat) :
    digit w i = digit v (if k ≤ i ∧ i < k+d then 2*k+d-1-i else i) := by
  simp only [exchange,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  split
  · rename_i hi
    rcases (show i = k ∨ i = k+d-1 ∨ (i = k+1 ∧ d = 3) by omega) with he|he|⟨he,hf⟩
    · rw [show 2*k+d-1-i = k+d-1 by omega,he,h₃]
    · rw [show 2*k+d-1-i = k by omega,he,h₄]
    rw [show 2*k+d-1-i = k+1 by omega,he,h₅.resolve_left (by omega)]
  rcases (show i < k ∨ k+d ≤ i by omega) with he|he
  · exact digit_of_low h₂ he
  exact digit_of_high h₁ he

theorem start_digits (i : Nat) (hi : i < 16) : digit start i = i := by
  exact of_decide_eq_true (all_true
    (p := fun a => decide (digit start a = a)) (n := 16) (by decide +kernel) hi)

structure Closed (rows terms : Nat → Nat) : Prop where
  first : state rows 0 = start
  verified : Block (checkNode rows terms) 0 count

end Orchard.Wiring.Orbit

#print axioms Orchard.Wiring.Orbit.digit_exchange
