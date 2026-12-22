import Orchard.CrossWidth

/-!
# A truncated score for transverse strips

The extra lengths above T receive no additional weight and the first
B columns receive no weight. The allowance is an integer expression
in the population cap, the strip length, and the two cutoffs.
-/

noncomputable section
open Finset

namespace Orchard.RealRows

def clipValue (T B n : ℕ) := min T n - B

def clipPair (T B M D : ℕ) :=
  min (2*(T-B)) (max (clipValue T B M) (D-2*B))

def clipSeparate (u T B i : ℕ) :=
  clipPair T B ((3*i+2*u-1)/2) ((6*i+3*u+1)/2)

def clipOutside (u T B i : ℕ) :=
  clipValue T B (i+u) + clipValue T B ((i+2*u-1)/2)

def clipLocal (m u T B : ℕ) :=
  max (m*((T-B)+clipValue T B ((m+u)/2)))
    (max (((List.range m).map (clipSeparate u T B)).sum)
      (((List.range m).map (clipOutside u T B)).sum))

def clipAllowance (A m T B : ℕ) :=
  let u := A-2*m
  min (2*m*clipValue T B ((A-3)/2))
    (if m ≤ u then 2*m*(T-B) else clipLocal m u T B)

namespace Clip

inductive Entry where
  | first
  | last
  | outside

def Fits (e : Entry) (k i j a b : ℕ) : Prop :=
  match e with
  | .first => a < k+i ∧ 2*b < k+i
  | .last => 2*a < k+j ∧ b < k+j
  | .outside => a < k ∧ b < k

def account (x y : Entry) (m u T B i j : ℕ) : ℕ :=
  match x, y with
  | .first, .first => clipSeparate u T B i
  | .last, .last => clipSeparate u T B j
  | .first, .outside | .outside, .first => clipOutside u T B i
  | .last, .outside | .outside, .last => clipOutside u T B j
  | _, _ => (T-B) + clipValue T B ((m+u)/2)

variable {m u i j a b n r k l a' b' T B : ℕ}

theorem pair {M D : ℕ} (hn : n ≤ M) (hr : r ≤ M) (hh : n+r ≤ D) :
    clipValue T B n + clipValue T B r ≤ clipPair T B M D := by
  unfold clipPair clipValue
  omega

theorem estimate {x y : Entry} (hx : Fits x k i j a b) (hy : Fits y l i j b' a')
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hu : k+l ≤ u+1) (hm : u < m) (he : i+j+1=m)
    (hn : n ≤ a+a'+1) (hr : r ≤ b+b'+1) :
    clipValue T B n + clipValue T B r ≤ account x y m u T B i j := by
  cases x <;> cases y <;> simp only [Fits,account] at *
  · apply pair <;> omega
  · unfold clipValue
    omega
  · unfold clipOutside clipValue
    omega
  · unfold clipValue
    omega
  · apply pair <;> omega
  · unfold clipOutside clipValue
    omega
  · unfold clipOutside clipValue
    omega
  · unfold clipOutside clipValue
    omega
  · unfold clipValue
    omega

theorem sum_range (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem sum_reverse (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range m, f (m-1-i) = ((List.range m).map f).sum := by
  rw [← sum_range]
  apply sum_bij' (fun i _ => m-1-i) (fun i _ => m-1-i)
  all_goals intro i hi; rw [mem_range] at hi
  · rw [mem_range]; omega
  · rw [mem_range]; omega
  · omega
  · omega

theorem sum_account (x y : Entry) (m u T B : ℕ) :
    ∑ i ∈ range m, account x y m u T B i (m-1-i) ≤ clipLocal m u T B := by
  cases x <;> cases y <;> simp only [account,clipLocal]
  all_goals first
    | exact (sum_range _ _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    | exact (sum_range _ _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
    | exact (sum_reverse _ _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    | exact (sum_reverse _ _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
    | rw [sum_const,card_range,smul_eq_mul]; exact le_max_left _ _

end Clip
end Orchard.RealRows

#print axioms Orchard.RealRows.Clip.estimate
#print axioms Orchard.RealRows.Clip.sum_account
