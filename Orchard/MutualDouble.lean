import Orchard.MutualEdge

/-!
# Propagating a pair of complete cycles

Once the two endpoints of a mutual edge have equal colours,
the pivot shares its complete cycle with one partner family.
Every other neighbour has colour zero on this family and
colour two on the other one.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {g : Point → G} {κ h : G}
  {u v w : Point × Run} {d : Run} {i : ℕ}

def Twin (S W : Finset Point) (κ : G) (g : Point → G) (u : Point × Run) (h : G) : Prop :=
  ∃ d, Track S W κ g u.1 d h ∧ d.partners = u.2.partners ∧
    ∀ j, j < d.m → double (W.image g) h (g u.1) (g (d.q j)) (g (d.r j))

theorem Reading.twin (a : Reading S W κ g u v d i)
    (hd : double (W.image g) (bearing g u) (g u.1) (g v.1) (g (d.r (i+1)))) :
    Twin S W κ g u (bearing g u) := by
  have hi : i+1 < d.m := by have := a.col.bound; omega
  have ht (j : ℕ) (hj : j < d.m) :
      double (W.image g) (bearing g u) (g u.1) (g (d.q j)) (g (d.r j)) := by
    unfold double
    rw [a.label.first_orbit a.dir hj hi,a.label.second_orbit a.dir hj hi,a.col.partner]
    exact hd
  exact ⟨d,⟨a.label,a.col.traced,a.dir,hd.1,fun j hj => (ht j hj).2.1,
    fun j hj => (ht j hj).2.2.1⟩,a.partners,ht⟩

theorem linked.equal (e : linked S u v) (hs : Spans S)
    (a : Labelled S W κ g u.1 u.2) (b : Labelled S W κ g v.1 v.2)
    (he : shade W g u = shade W g v) :
    shade W g u = 0 ∧ bearing g u = bearing g v ∧
    orbit (bearing g u) (g u.1) = orbit (bearing g u) (g v.1) ∧
    Twin S W κ g u (bearing g u) := by
  obtain ⟨d,i,ha,ht,hb⟩ := e.read hs a b
  have hn : g u.1 ≠ g v.1 := fun hh => e.ne (a.model.inj a.pivot b.pivot hh)
  have hd : double (W.image g) (bearing g u) (g u.1) (g v.1) (g (d.r (i+1))) := by
    by_contra hnd
    exact slot_ne hn (fun h' => False.elim (hnd h')) (ha.tint.symm.trans (he.trans hb))
  exact ⟨ha.tint.trans (double_colours hd).1,ht,hd.2.1,ha.twin hd⟩

theorem Twin.neighbour (a : Twin S W κ g u (bearing g u)) (hs : Spans S)
    (e : linked S u v) (b : Labelled S W κ g u.1 u.2) (c : Labelled S W κ g v.1 v.2) :
    shade W g v = 0 ∨ shade W g v = 2 := by
  obtain ⟨d,hd,hp,ht⟩ := a
  obtain ⟨f,i,hf,_,hu⟩ := e.read hs b c
  have hm : v.1 ∈ d.partners := hp.symm ▸ e.partner
  rcases Run.partners_cases hm with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · have hr := hd.label.valid.central k hk
    rw [he] at hr
    rw [hu,hf.col.regular.unique hr,← he]
    exact .inl (double_colours (ht k hk)).2.1
  have hr := (hd.label.valid.central k hk).swap_last
  rw [he] at hr
  rw [hu,hf.col.regular.unique hr,← he]
  exact .inr (double_colours (ht k hk)).2.2

theorem Track.first_of_link (a : Track S W κ g u.1 d h)
    (he : d.partners = u.2.partners) (e : linked S u v)
    (ho : orbit h (g u.1) = orbit h (g v.1)) : d.hasFirst v.1 := by
  have hm : v.1 ∈ d.partners := he.symm ▸ e.partner
  rcases Run.partners_cases hm with hh|⟨k,hk,hk'⟩
  · exact hh
  rw [← hk'] at ho
  exact False.elim (a.other _ hk ho)

end Orchard.RealRows

#print axioms Orchard.RealRows.linked.equal
#print axioms Orchard.RealRows.Twin.neighbour
