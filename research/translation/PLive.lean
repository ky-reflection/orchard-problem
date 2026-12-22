import research.translation.PPole
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

variable {g : Rechart} {t : ℕ}
theorem away (b : B ∈ axes S) (w : On O B) (hr : Regular S x y z)
    (u : y ∈ B) : O ≠ lift x := fun e =>
  hr.swap.avoids (ax b) (rich b) u ((rm (ax b)).mp (e ▸ w))

theorem apart (b : B ∈ axes S) (w : On O B) (o : Normal O) (h : Pole S O g)
    (hr : Regular S x y z) (u : y ∈ B) (n : O ≠ lift y)
    (hx : g.good x) (hy : g.good y) : (g.image y).1 ≠ (g.image x).1 :=
  fun e => hr.swap.avoids (ax b) (rich b) u
    ((through (ax b) o w u n).mp ((h.col hy hx).mp e))

theorem upright {d : Run} (m : Walk S A B C p d) (o : Normal O) (h : Pole S O g)
    (a : On O A) (b : On O B) (c : On O C) :
    Rechart.Upright S g p d (g.image (d.q 0)).1 (g.image (d.r 0)).1 := by
  have f := m.valid.five
  have i : 0 < d.m := by omega
  have reg := m.valid.central 0 i
  have q (j) (hj : j < d.m) : O ≠ lift (d.q j) :=
    away m.a a (m.valid.central _ hj).swap m.pivot
  have r (j) (hj : j < d.m) : O ≠ lift (d.r j) :=
    away m.a a (m.valid.central _ hj).swap_last.swap m.pivot
  have gp := h.finite p reg.p_mem (away m.b b reg (m.cols _ i).1)
  have gq (j) (hj : j < d.m) := h.finite _ (m.valid.central _ hj).q_mem (q _ hj)
  have gr (j) (hj : j < d.m) := h.finite _ (m.valid.central _ hj).r_mem (r _ hj)
  have plus := m.valid.plus 0 (by omega)
  have n := away m.b b plus (m.cols 1 (by omega)).1
  have gu := h.finite _ plus.p_mem n
  exact ⟨m.valid,m.traced,gp,⟨gu,h.same o (ax m.a) a m.off m.pivot n gu gp⟩,
    fun j hj => ⟨gq _ hj,h.same o (ax m.b) b (m.cols _ hj).1 (m.cols _ i).1
      (q _ hj) (gq _ hj) (gq _ i)⟩,
    fun j hj => ⟨gr _ hj,h.same o (ax m.c) c (m.cols _ hj).2 (m.cols _ i).2
      (r _ hj) (gr _ hj) (gr _ i)⟩,
    apart m.b b o h reg (m.cols _ i).1 (q _ i) gp (gq _ i),
    apart m.c c o h reg.swap_last (m.cols _ i).2 (r _ i) gp (gr _ i),
    apart m.b b o h reg.swap_last.swap.swap_last (m.cols _ i).1 (q _ i) (gr _ i) (gq _ i)⟩

def Live (S : Finset Point) (t : ℕ) (g : Rechart) (x y z : Point) :=
  ∃ (d : Run) (i : ℕ) (b c : ℝ), Rechart.Upright S g x d b c ∧
    Rechart.Upright S g x d.flip c b ∧ 0 < i ∧ i+1 < d.m ∧
    d.q i = y ∧ d.r i = z ∧ t+3 ≤ d.m

theorem live {w : Sync.View S x y z} (f : Sync.Frame S x y z A B C)
    (e : Sync.Aligned w A B C) (l : t+3 ≤ w.d.m) (o : Normal O) (h : Pole S O g)
    (a : On O A) (b : On O B) (c : On O C) : Live S t g x y z := by
  have k : Walk S A C B x w.d.flip :=
    ⟨axis_in f.1,axis_in f.2.2.1,axis_in f.2.1,f.2.2.2.2.2.symm,f.2.2.2.2.1.symm,
      f.1.center,e.2.1,w.valid.flip,w.traced.flip,fun j hj => (e.2.2 j hj).symm⟩
  exact ⟨w.d,w.i,_,_,upright (walk f e) o h a b c,upright k o h a c b,
    w.prev,w.next,w.left,w.right,l⟩

def active (S : Finset Point) (t : ℕ) (g : Rechart) :=
  S.filter fun y => ∃ x z, Live S t g x y z

theorem Live.mem (h : Live S t g x y z) : y ∈ active S t g := by
  refine mem_filter.mpr ⟨?_,x,z,h⟩
  obtain ⟨d,i,b,c,u,_,_,hi,rfl,_⟩ := h
  exact (u.valid.central i (by omega)).q_mem

theorem Live.vertical {T : Triples} (h : ∀ x y z, T x y z → Live S t g x y z) :
    Vertical S T := by
  apply g.vertical
  intro x y z hT
  obtain ⟨d,i,b,c,u,v,hi,hj,a,k,_⟩ := h x y z hT
  exact ⟨d,i,b,c,u,v,hi,hj,a,k⟩

end Orchard.RealRows.TheoremC.Pencil
