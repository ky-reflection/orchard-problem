import research.translation.WeightedRolle
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
namespace Family
variable {ι : Type} {W : Family ι} {f g : Fn ι}

structure Good (W : Family ι) (R : Fn ι → Prop) : Prop where
  const (a) : R (K a)
  add {f g : Fn ι} : R f → R g → R (f+g)
  sub {f g : Fn ι} : R f → R g → R (f-g)
  mul {f g : Fn ι} : R f → R g → R (f*g)
  diff {f : Fn ι} : R f → ∃ g, R g ∧ W.D f g
  split {f : Fn ι} : R f → W.Split f

theorem good_rat (W : Family ι) : Good W W.Rat :=
  ⟨Rat.const,Rat.add,Rat.sub,Rat.mul,Rat.diff,Rat.split⟩

def Block (R : Fn ι → Prop) (x : Fn ι) : ℕ → Fn ι → Prop
  | 0, f => R f
  | n+1, f => ∃ q r, R q ∧ Block R x n r ∧ f = q*x^(n+1)+r

def Adj (R : Fn ι → Prop) (x f : Fn ι) := ∃ n, Block R x n f

namespace Good
variable {R : Fn ι → Prop} {x dx : Fn ι} {n m : ℕ} (h : Good W R)
include h

theorem zero : R 0 := h.const (fun _ => 0)
theorem one : R 1 := h.const (fun _ => 1)
theorem up (e : Block R x n f) : Block R x (n+1) f :=
  ⟨0,f,h.zero,e,by rw [zero_mul,zero_add]⟩

theorem raise (e : Block R x n f) (l : n ≤ m) : Block R x m f := by
  induction l with
  | refl => exact e
  | step _ ih => exact h.up ih

theorem plus (u : Block R x n f) (v : Block R x n g) : Block R x n (f+g) := by
  induction n generalizing f g with
  | zero => exact h.add u v
  | succ n ih =>
    obtain ⟨q,r,a,b,rfl⟩ := u
    obtain ⟨p,s,c,d,rfl⟩ := v
    exact ⟨q+p,r+s,h.add a c,ih b d,by ring⟩

theorem times (u : R f) (v : Block R x n g) : Block R x n (f*g) := by
  induction n generalizing g with
  | zero => exact h.mul u v
  | succ n ih =>
    obtain ⟨p,s,c,d,rfl⟩ := v
    exact ⟨f*p,f*s,h.mul u c,ih d,by ring⟩

theorem minus (u : Block R x n f) (v : Block R x n g) : Block R x n (f-g) := by
  have b : R (-1) := by simpa using h.sub h.zero h.one
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.plus u (h.times b v)

theorem mono (u : R f) (x : Fn ι) (n : ℕ) : Block R x n (f*x^n) := by
  cases n with
  | zero => rw [pow_zero,mul_one]; exact u
  | succ n => exact ⟨f,0,u,h.raise (n := 0) h.zero (Nat.zero_le _),by rw [add_zero]⟩

theorem grow (v : Block R x n g) : Block R x (n+1) (x*g) := by
  induction n generalizing g with
  | zero => simpa [mul_comm] using h.mono (f := g) v x 1
  | succ n ih =>
    obtain ⟨p,s,c,d,rfl⟩ := v
    exact ⟨p,x*s,c,ih d,by ring⟩

theorem product (u : Block R x n f) (v : Block R x m g) : Adj R x (f*g) := by
  induction n generalizing f g m with
  | zero => exact ⟨_,h.times u v⟩
  | succ n ih =>
    obtain ⟨q,r,a,b,rfl⟩ := u
    obtain ⟨i,c⟩ := ih (h.mono a x n) (h.grow v)
    obtain ⟨j,d⟩ := ih b v
    rw [show (q*x^(n+1)+r)*g = q*x^n*(x*g)+r*g by ring]
    exact ⟨max i j,h.plus (h.raise c (le_max_left _ _)) (h.raise d (le_max_right _ _))⟩
variable (u : R dx) (d : W.D x dx)
include u d

theorem descend (v : Block R x n f) :
    (∃ g, Block R x n g ∧ W.D f g) ∧ W.Split f := by
  induction n generalizing f with
  | zero => exact ⟨h.diff v,h.split v⟩
  | succ n ih =>
    obtain ⟨q,r,a,b,rfl⟩ := v
    obtain ⟨dq,aq,hq⟩ := h.diff a
    obtain ⟨⟨dr,br,hr⟩,z⟩ := ih b
    let k := K (fun _ : ι => ((n+1:ℕ):ℝ))
    let y := (q*k*dx)*x^n+dr
    have yy : Block R x n y := h.plus (h.mono (h.mul (h.mul a (h.const _)) u) _ _) br
    have df : W.D (q*x^(n+1)+r) (dq*x^(n+1)+y) := by
      intro i t m
      have j := ((hq i t m).mul ((d i t m).pow (n+1))).add (hr i t m)
      simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,y,k,K]
      convert j using 1
      simp only [Nat.add_sub_cancel,Pi.pow_apply]
      ring
    refine ⟨⟨_,⟨_,_,aq,yy,rfl⟩,df⟩,?_⟩
    have l := (ih (h.minus (h.times a yy) (h.times aq b))).2
    apply weighted (h.split a) l z hq df (by ring)
    intro i t eq
    simp [eq]

theorem adjoin : Good W (Adj R x) where
  const a := ⟨0,h.const a⟩
  add := by
    rintro f g ⟨n,a⟩ ⟨m,b⟩
    exact ⟨max n m,h.plus (h.raise a (le_max_left _ _)) (h.raise b (le_max_right _ _))⟩
  sub := by
    rintro f g ⟨n,a⟩ ⟨m,b⟩
    exact ⟨max n m,h.minus (h.raise a (le_max_left _ _)) (h.raise b (le_max_right _ _))⟩
  mul := by rintro f g ⟨_,a⟩ ⟨_,b⟩; exact h.product a b
  diff := by
    rintro f ⟨n,a⟩
    obtain ⟨g,b,e⟩ := (h.descend u d a).1
    exact ⟨_,⟨_,b⟩,e⟩
  split := by rintro f ⟨n,a⟩; exact (h.descend u d a).2

end Good

end Family
end Orchard.ZeroCount
