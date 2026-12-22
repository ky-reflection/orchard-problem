import Orchard.MutualTriangle

/-!
# Read a mutual edge in one coordinate system

Temporarily assign zero to the auxiliary colour. Reading a
crossing in both directions gives the same step and third
point. Equal colours can then arise only from two complete
cycles, with both endpoints on the repeated one.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

namespace Mutual

variable {G : Type*} [AddCommGroup G] {A : Finset G} {h x y z : G}

def blank (_ _ _ _ : G) : ℤ := 0

theorem double_colours (hd : double A h x y z) :
    slot A h blank x y z = 0 ∧ slot A h blank y x z = 0 ∧ slot A h blank z x y = 2 := by
  obtain ⟨hn,he,hf,hu,hv⟩ := hd
  simp only [slot,pairSlot,← he,hf,hf.symm,ite_false,ite_true,hn.ne',hu,hv,not_true_eq_false,
    or_self,blank]
  decide

end Mutual

namespace RealRows

open Mutual
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {g : Point → G} {κ h : G}
  {u v w : Point × Run} {d : Run} {i : ℕ}

def linked (S : Finset Point) (u v : Point × Run) : Prop :=
  u.2.Inside S u.1 v.1 ∧ v.2.Inside S v.1 u.1

def shade (W : Finset Point) (g : Point → G) (u : Point × Run) :=
  u.2.colour W g blank u.1

def bearing (g : Point → G) (u : Point × Run) := u.2.heading u.1 g

structure Reading (S W : Finset Point) (κ : G) (g : Point → G)
    (u v : Point × Run) (d : Run) (i : ℕ) : Prop where
  label : Labelled S W κ g u.1 d
  col : Interior S u.1 v.1 d i
  partners : d.partners = u.2.partners
  dir : d.heading u.1 g = bearing g u
  tint : shade W g u = slot (W.image g) (bearing g u) blank (g u.1) (g v.1) (g (d.r (i+1)))

theorem read_strip (a : Labelled S W κ g u.1 u.2) (hu : u.2.Inside S u.1 v.1) :
    ∃ d i, Reading S W κ g u v d i := by
  have hc (d : Run) : d.agrees W g blank u.1 := fun _ _ _ => rfl
  obtain ⟨b,i,hi⟩ := hu
  cases b
  · change Interior S u.1 v.1 u.2 i at hi
    refine ⟨u.2,i,a,hi,rfl,rfl,?_⟩
    have := hi.bound
    rw [← hi.partner]
    exact a.colour_const (hc _) (hc _) (by omega)
  change Interior S u.1 v.1 u.2.flip i at hi
  refine ⟨u.2.flip,i,a.flip,hi,Run.partners_flip _,a.flip_heading,?_⟩
  have := hi.bound
  rw [shade,← a.flip_colour,bearing,← a.flip_heading,← hi.partner]
  exact a.flip.colour_const (hc _) (hc _) (by omega)

namespace linked

variable (e : linked S u v)
include e

theorem symm : linked S v u := ⟨e.2,e.1⟩

theorem partner : v.1 ∈ u.2.partners := by
  obtain ⟨b,i,hi⟩ := e.1
  have := hi.bound
  rw [← hi.partner]
  cases b
  · exact Run.q_mem (by simp at this; omega)
  exact Run.r_mem (by simp [Run.flip] at this; omega)

theorem ne : u.1 ≠ v.1 := by
  obtain ⟨_,_,hi⟩ := e.1
  exact hi.regular.pq

theorem read (hs : Spans S) (a : Labelled S W κ g u.1 u.2)
    (b : Labelled S W κ g v.1 v.2) :
    ∃ d i, Reading S W κ g u v d i ∧ bearing g u = bearing g v ∧
      shade W g v = slot (W.image g) (bearing g u) blank (g v.1) (g u.1) (g (d.r (i+1))) := by
  obtain ⟨d,i,hd⟩ := read_strip (v := v) a e.1
  obtain ⟨f,j,hf⟩ := read_strip (v := u) b e.2
  have he : bearing g u = bearing g v := by
    rw [← hd.dir,← hf.dir,Run.heading,Run.heading]
    rcases hd.label.transverse_step hs hd.col hf.col with he|he
    · rw [he]
    rw [he,step_neg]
  refine ⟨d,i,hd,he,?_⟩
  rw [hf.tint,he,hd.col.regular.unique hf.col.regular.swap]

end linked
end RealRows
end Orchard

#print axioms Orchard.Mutual.double_colours
#print axioms Orchard.RealRows.linked.read
