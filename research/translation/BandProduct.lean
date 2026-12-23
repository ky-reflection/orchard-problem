import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Orchard.RealRows.TheoremC.Spectrum.Band

def size (p q N : ℕ) := (N/(36*p*q)).sqrt + 1

def prod (p q a s t : ℕ) := 4*(3*p*(s-t)+a)*(3*q*(s+t)+1)

theorem expand {p q a s t : ℕ} (h : t ≤ s) :
    prod p q a s t + 36*p*q*t^2 + 12*p*t =
    36*p*q*s^2 + 12*p*s + 12*q*a*(s+t) + 4*a := by
  unfold prod
  generalize e : s-t = b
  rw [show s = b+t by omega]
  ring

theorem approx {p q N : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let s := size p q N
    N < 36*p*q*s^2 ∧ 36*p*q*s^2 ≤ N+72*p*q*s := by
  let k := 36*p*q
  have pos : 0 < k := by unfold k; positivity
  let x := (N/k).sqrt
  have a := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt (N/k))
  have b := (Nat.mul_le_mul_right k (Nat.sqrt_le (N/k))).trans (Nat.div_mul_le_self N k)
  change N < k*(x+1)^2 ∧ k*(x+1)^2 ≤ N+72*p*q*(x+1)
  change N < (x+1)*(x+1)*k at a
  change x*x*k ≤ N at b
  unfold k at *
  constructor <;> nlinarith only [a,b,show 0 ≤ p*q from Nat.zero_le _]

/-- The slope p/q stays fixed. The first crossing costs only O(sqrt s)
and preserves the required residue of the product modulo three. -/
theorem crossing {p q N : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 8 ≤ size p q N) :
    ∃ t e l : ℕ, let s := size p q N
      let d := 3*q*(s+(t+1))+1
      4*l*d + 3*e = N ∧ t^2 ≤ 4*s ∧ e ≤ 72*p*q*(t+1) := by
  let s := size p q N
  let a := N%3
  have ha : a ≤ 2 := by unfold a; omega
  obtain ⟨hi,lo⟩ := approx (N := N) hp hq
  change N < 36*p*q*s^2 at hi
  change 36*p*q*s^2 ≤ N+72*p*q*s at lo
  change 8 ≤ s at hs
  have k : 0 < p*q := by positivity
  have w := Nat.mul_le_mul_left (p*q) hs
  have x : q*s ≤ p*q*s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp)
  have y : p*s ≤ p*q*s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)
  have last : prod p q a s s ≤ N := by
    unfold prod
    rw [Nat.sub_self,mul_zero,zero_add]
    nlinarith only [lo,k,w,x,Nat.mul_le_mul_left (q*s) ha,ha,
      Nat.mul_le_mul_left (p*q*s) hs]
  have ex : ∃ t : ℕ, prod p q a s t ≤ N := ⟨s,last⟩
  let i := Nat.find ex
  have c : prod p q a s i ≤ N := Nat.find_spec ex
  have is : i ≤ s := Nat.find_min' ex last
  have ip : i ≠ 0 := by
    intro h
    rw [h] at c
    have z := expand (p := p) (q := q) (a := a) (Nat.zero_le s)
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at z
    omega
  obtain ⟨t,it⟩ := Nat.exists_eq_succ_of_ne_zero ip
  rw [it] at c is
  have b : N < prod p q a s t := lt_of_not_ge (Nat.find_min ex (show t < i by omega))
  have j := expand (p := p) (q := q) (a := a) (show t ≤ s by omega)
  have f := expand (p := p) (q := q) (a := a) is
  have u : t^2 ≤ 4*s := by
    apply Nat.le_of_mul_le_mul_left _ k
    have z := Nat.mul_le_mul_left q (Nat.mul_le_mul ha (show s+t ≤ 2*s by omega))
    nlinarith only [j,b,lo,z,w,k,x,y,ha,Nat.zero_le (p*t)]
  have v : N ≤ prod p q a s (t+1) + 72*p*q*(t+1) := by
    nlinarith only [j,f,b,Nat.zero_le (q*a),Nat.le_mul_of_pos_right p hq]
  let L := 3*p*(s-(t+1))+a
  have mod : prod p q a s (t+1) % 3 = N%3 := by
    unfold prod
    simp [Nat.mul_mod,Nat.add_mod,a]
  refine ⟨t,(N-prod p q a s (t+1))/3,L,?_⟩
  change prod p q a s (t+1) + 3*((N-prod p q a s (t+1))/3) = N ∧ _
  change prod p q a s (t+1) ≤ N at c
  exact ⟨by omega,u,by omega⟩

end Orchard.RealRows.TheoremC.Spectrum.Band
