import research.translation.PPack
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {t : ℕ} {g : Rechart}

/-- Pack inside a local pool. The ambient set still determines all canonical steps. -/
theorem ap_local {U : Finset Point} (ht : 0 < t)
    (supply : ∀ x ∈ U, t ≤ (U.filter (close S t g x)).card) :
    ∃ m : ℕ, m*t ≤ U.card ∧ APcover g (4*t+1) (range m) U := by
  obtain ⟨A,_,k,h⟩ := pack ht U U (fun x => U.filter (close S t g x))
    (fun _ _ => filter_subset _ _) supply
  let Q := fun (i : ℕ) => if e : i < A.card then (A.equivFin.symm ⟨i,e⟩).val else (0,0)
  let s := fun i => Rechart.step S g (Q i)
  refine ⟨A.card,k,fun i => (g.image (Q i)).1,fun i => g.Y (Q i) - (2*t:ℝ)*s i,
    s,fun i _ => (Rechart.step_pos S g (Q i)).ne',?_⟩
  intro x hx
  obtain ⟨q,hq,r,hr,hr'⟩ := h x hx
  obtain ⟨gx,_,a,b,i,hi,e⟩ := (mem_filter.mp hr).2
  obtain ⟨_,_,c,d,j,hj,l⟩ := (mem_filter.mp hr').2
  let m := A.equivFin ⟨q,hq⟩
  have eq : Q m.val = q := by
    unfold Q
    rw [dite_eq_left m.isLt]
    exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨q,hq⟩)
  refine ⟨m.val,mem_range.mpr m.isLt,gx,?_,2*t+j-i,by omega,?_⟩
  · dsimp only; rw [eq]; exact a.symm.trans c
  dsimp only [s]
  rw [eq,Nat.cast_sub (by omega : i ≤ 2*t+j),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [← b,d] at e
  linear_combination l-e

theorem ap_active (ht : 0 < t) (g : Rechart) (S : Finset Point) :
    ∃ m : ℕ, m*t ≤ (active S t g).card ∧ APcover g (4*t+1) (range m) (active S t g) :=
  ap_local ht (fun _ hx => active_neighbours hx)

theorem ap (ht : 0 < t) (g : Rechart) (S : Finset Point) :
    ∃ m : ℕ, m*t ≤ S.card ∧ APcover g (4*t+1) (range m) (active S t g) := by
  obtain ⟨m,k,h⟩ := ap_active ht g S
  exact ⟨m,k.trans (card_filter_le _ _),h⟩

theorem APmono {A : Finset ℕ} {U V : Finset Point}
    (a : APcover g t A U) (h : V ⊆ U) : APcover g t A V := by
  obtain ⟨x,y,s,n,k⟩ := a
  exact ⟨x,y,s,n,fun p hp => k p (h hp)⟩

end Orchard.RealRows.TheoremC.Pencil
