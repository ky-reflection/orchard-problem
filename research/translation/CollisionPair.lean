import research.translation.CollisionRows
import research.translation.CollisionChart
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

open Lemniscate
open scoped Lemniscate

/-- The zero of the cyclic group maps to O. It is among the holes. -/
theorem first {w : ℕ} [NeZero (w*(w+2))] (p : 18 ≤ w) (a : w%2 = 0) (b : w%3 = 0) :
    ∃ (R : Finset (ZMod (w*(w+2)))) (S : Finset Point),
      0 ∈ R ∧ CompletionClosed 0 R ∧ Counts R w 0 w 0 ∧ Placed R S ∧
      S.card = w*(w+1) ∧ weight S = w ∧ 2*defects S + 3*w = (w+2)*(w*(w+1)) := by
  obtain ⟨R,z,cl,h⟩ := subgroup (w := w) (by omega) a b
  obtain ⟨g,i,_⟩ := Second.arc_embedding (w*(w+2))
  have st (x y) : star (g x) (g y) = g (-(x+y)) := by rw [star_neg,map_neg,map_add]
  have fin (x) (hx : x ∈ univ \ R) : (g x).rep.z = 1 := by
    apply Nested.affine
    intro e
    have eq := i (e.trans (map_zero g).symm)
    exact (mem_sdiff.mp hx).2 (eq.symm ▸ z)
  obtain ⟨S,t,n,e,k⟩ := realize (n := w*(w+1)) h (by ring) (by nlinarith) (by nlinarith) g i st fin
  exact ⟨R,S,z,cl,h,t,n,e,by simpa using k⟩

/-- The second cyclic group is translated by a flex outside the group,
so that its zero label survives in the same affine chart. -/
theorem second (k : ℕ) (p : 3 ≤ k) :
    let w := 6*k
    let j := k+1
    let R := punctured ((w+1)^2) (w+1) (2*j+1)
    0 ∉ R ∧ Counts R (w+1) ((w+1)^2-6*j) (w+1) 1 ∧
    ∃ S : Finset Point, Placed R S ∧ S.card = w*(w+1) ∧ weight S = w+1 ∧
      2*defects S + 3*w = (w+2)*(w*(w+1)) := by
  let w := 6*k
  let j := k+1
  let M := (w+1)^2
  let R := punctured M (w+1) (2*j+1)
  have hw : 18 ≤ w := by unfold w;omega
  have hc : Nat.Coprime 3 M := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show (w+1)%3 = 1 by unfold w;omega]
    decide
  have ht : Nat.Coprime 2 M := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show (w+1)%2 = 1 by unfold w;omega]
    decide
  have v : 2*(2*j+1) ≤ w+1 := by unfold j w;omega
  have l : 3*(w+1) < M := by unfold M; nlinarith
  have h : Counts R (w+1) (M-6*j) (w+1) 1 := by
    have a := punctured_counts (by omega) v l (by omega) ht hc
    rw [show 3*(2*j+1-1)=6*j by omega] at a
    exact a
  have z := (pattern (by omega) v l (by omega)).2.1
  refine ⟨z,h,?_⟩
  obtain ⟨g,i,aff,st⟩ := Nested.shifted M hc
  let f (x : ZMod M) := g (x,0)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst (i e)
  have step (x y) : star (f x) (f y) = f (-(x+y)) := by
    unfold f
    rw [st]
    simp
  obtain ⟨S,t,n,e,d⟩ := realize (n := w*(w+1)) h (by unfold M;ring)
    (by nlinarith) (by nlinarith) f inj step (fun x _ => aff _)
  refine ⟨S,t,n,e,?_⟩
  have u : 6*j=w+6 := by unfold j w;omega
  have q : 6*j ≤ M := by omega
  have b := Nat.sub_add_cancel q
  unfold M at b d
  change 2*defects S + 3*w = (w+2)*(w*(w+1))
  nlinarith only [b,d,u]

/-- A collision at each k, with both counts exact in the original real plane.
Both constructions have no outsiders in their canonical parents. -/
theorem exact_pair (k : ℕ) (hk : 3 ≤ k) :
    let w := 6*k
    let n := w*(w+1)
    ∃ S T : Finset Point, S.card = n ∧ T.card = n ∧
      (linesOfSize S 3).card = (linesOfSize T 3).card ∧
      weight S = w ∧ weight T = w+1 ∧
      2*defects S + 3*w = (w+2)*n ∧ defects S = defects T ∧
      S.image lift ⊆ model S ∧ T.image lift ⊆ model T := by
  let w := 6*k
  have big : 18 ≤ w := by unfold w;omega
  have : NeZero (w*(w+2)) := ⟨by positivity⟩
  obtain ⟨_,S,_,_,_,⟨_,_,_,_,im,s⟩,sn,sw,sd⟩ := first big
    (by unfold w;omega) (by unfold w;omega)
  obtain ⟨_,_,T,⟨_,_,_,_,it,t⟩,tn,tw,td⟩ := second k hk
  change T.card = w*(w+1) at tn
  change 2*defects T + 3*w = (w+2)*(w*(w+1)) at td
  have eq : defects S = defects T := by omega
  refine ⟨S,T,sn,tn,?_,sw,tw,sd,eq,?_,?_⟩
  · have x := pair_balance S
    have y := pair_balance T
    rw [sn,eq] at x
    rw [tn] at y
    exact (show triples S = triples T by omega)
  · rw [im,s]; exact image_mono _ (image_mono _ (subset_univ _))
  rw [it,t]; exact image_mono _ (image_mono _ (subset_univ _))

#print axioms exact_pair

end Spectrum.Collision
end Orchard.RealRows.TheoremC
