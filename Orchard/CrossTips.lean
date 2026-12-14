import Orchard.BasePair
import Orchard.StripRows

/-!
# Identifying neighbouring columns at a transverse crossing

For an interior column the two triangular bases are intrinsic
to the crossing. Completing the two neighbouring triples recovers
the two first rows. Completing once more recovers a partner two
steps away, when that column is present.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open Orchard.Dual (Face IsBase Spans Row)

variable {S : Finset Point} {p q r t b c z : Point}

structure Tip (S : Finset Point) (p q t b c : Point) : Prop where
  base : IsBase S p q t
  left : Regular S p t b
  right : Regular S q t c

def Second (S : Finset Point) (p q t z : Point) : Prop :=
  ∃ b c, Tip S p q t b c ∧ Regular S b c z

theorem Tip.swap (h : Tip S p q t b c) : Tip S q p t c b :=
  ⟨h.base.swap,h.right,h.left⟩

theorem Second.swap (h : Second S p q t z) : Second S q p t z := by
  obtain ⟨b,c,ht,hz⟩ := h
  exact ⟨c,b,ht.swap,hz.swap⟩

theorem Tip.unique {u v : Point} (h : Tip S p q t b c) (k : Tip S p q t u v) :
    b = u ∧ c = v := ⟨h.left.unique k.left,h.right.unique k.right⟩

theorem Second.unique {x : Point} (h : Second S p q t z) (k : Second S p q t x) : z = x := by
  obtain ⟨b,c,ht,hz⟩ := h
  obtain ⟨u,v,hu,hx⟩ := k
  obtain ⟨rfl,rfl⟩ := ht.unique hu
  exact hz.unique hx

namespace Run

def Traced (d : Run) (S : Finset Point) (p : Point) : Prop :=
  ∀ i, i+1 < d.m →
    IsBase S p (d.q (i+1)) (d.r i) ∧ IsBase S p (d.q i) (d.r (i+1))

def region (d : Run) (p : Point) := d.partners ∪ d.rows p

variable {d : Run} {i : ℕ}

theorem Traced.flip (h : d.Traced S p) : d.flip.Traced S p := by
  intro i hi
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := h i hi
  exact ⟨⟨B,hb.swap⟩,⟨A,ha.swap⟩⟩

theorem traced_of_row {m k : ℕ} {q r : ℕ → Point} {A : ℕ → Finset Point} {u v : Point}
    (h : Row S m p q r A k) (hs : Spans S)
    (hg : ∀ i, i+1 < m → Dual.Tri S (Dual.flip (A i) p)) :
    (Run.mk m q r u v).Traced S p := by
  intro i hi
  change i+1 < m at hi
  have f := h.face i hi
  exact ⟨⟨A i,f.swap⟩,⟨_,f.turn hs (hg i hi)
    (h.central i (by omega)).swap_last (h.central (i+1) hi)⟩⟩

theorem prior_tip (h : d.Valid S p) (ht : d.Traced S p) (hi : i+2 < d.m) :
    Tip S p (d.q (i+1)) (d.r i) (d.q i) d.u :=
  ⟨(ht i (by omega)).1,(h.central i (by omega)).swap_last,
    (h.plus i (by omega)).swap.swap_last⟩

theorem after_tip (h : d.Valid S p) (ht : d.Traced S p) (hi : i+2 < d.m) :
    Tip S p (d.q (i+1)) (d.r (i+2)) (d.q (i+2)) d.v :=
  ⟨(ht (i+1) hi).2,(h.central (i+2) hi).swap_last,
    (h.minus (i+1) hi).swap_last.swap.swap_last⟩

theorem prior_second (h : d.Valid S p) (ht : d.Traced S p) (hi : i+2 < d.m) (h₀ : 0 < i) :
    Second S p (d.q (i+1)) (d.r i) (d.r (i-1)) := by
  refine ⟨_,_,prior_tip h ht hi,?_⟩
  have hh := (h.plus (i-1) (by omega)).swap
  rwa [Nat.sub_add_cancel h₀] at hh

theorem after_second (h : d.Valid S p) (ht : d.Traced S p) (hi : i+3 < d.m) :
    Second S p (d.q (i+1)) (d.r (i+2)) (d.r (i+3)) :=
  ⟨_,_,after_tip h ht (by omega : i+2 < d.m),(h.minus (i+2) hi).swap_last.swap⟩

end Run
end Orchard.RealRows

#print axioms Orchard.RealRows.Second.unique
#print axioms Orchard.RealRows.Run.traced_of_row
#print axioms Orchard.RealRows.Run.prior_second
#print axioms Orchard.RealRows.Run.after_second
