import Orchard.MutualDouble
import Orchard.MutualRepeats

/-!
# The mutual edge bound on a smooth set

A single external original suffices to handle two complete orbits.
Neither a real topology on the group nor a two-colouring of the
exceptional orbit is required.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans)

variable {G : Type*} [AddCommGroup G] {S W : Finset Point} {g : Point → G} {κ : G}
  {u v w : Point × Run} {x : Point}

theorem linked.no_mono (hs : Spans S) (hx : x ∈ S \ W)
    (a : Labelled S W κ g u.1 u.2) (b : Labelled S W κ g v.1 v.2)
    (c : Labelled S W κ g w.1 w.2) (e : linked S u v) (f : linked S v w)
    (t : linked S w u) (he : shade W g u = shade W g v) (hf : shade W g v = shade W g w) :
    False := by
  obtain ⟨_,huv,h₁,hu⟩ := e.equal hs a b he
  obtain ⟨_,hvw,h₂,hv⟩ := f.equal hs b c hf
  obtain ⟨_,_,h₃,hw⟩ := t.equal hs c a (he.trans hf).symm
  rw [← huv] at hvw h₂ hv
  rw [← hvw] at hw h₃
  obtain ⟨d,hd,hd',_⟩ := hu
  obtain ⟨j,hj,hj',_⟩ := hv
  obtain ⟨k,hk,hk',_⟩ := hw
  exact hd.triangle hs hx hj hk
    (hd.first_of_link hd' e h₁) (hd.first_of_link hd' t.symm h₃.symm)
    (hj.first_of_link hj' e.symm h₁.symm) (hj.first_of_link hj' f h₂)
    (hk.first_of_link hk' t h₃) (hk.first_of_link hk' f.symm h₂.symm)

theorem mutual_rules (hs : Spans S) (hx : x ∈ S \ W) (L : Finset (Point × Run))
    (hl : ∀ u ∈ L, Labelled S W κ g u.1 u.2) :
    Rules L (shade W g) (linked S) := by
  refine ⟨fun {_ _} e => e.symm,fun _ _ e => e.ne rfl,fun _ _ => slot_range _ _ _ _ _ _,?_⟩
  intro u hu v hv w hw e t f he
  obtain ⟨h₀,_,_,ha⟩ := e.equal hs (hl u hu) (hl v hv) he
  refine ⟨h₀,?_⟩
  rcases ha.neighbour hs t (hl u hu) (hl w hw) with h|h
  · exact (e.no_mono hs hx (hl u hu) (hl v hv) (hl w hw) f t.symm he
      (he.symm.trans (h₀.trans h.symm))).elim
  exact h

theorem mutual_bound (hs : Spans S) (hx : x ∈ S \ W) (L : Finset (Point × Run))
    (E : Finset (Point × Point)) (hl : ∀ u ∈ L, Labelled S W κ g u.1 u.2)
    (hm : ∀ z ∈ E, Reciprocal S L z) :
    3*E.card ≤ 2*W.card*L.card := by
  refine (mutual_rules hs hx L hl).count W Prod.fst E (fun u h => (hl u h).pivot) ?_
  intro z hz
  obtain ⟨d,e,hd,he,ht,ht'⟩ := hm z hz
  exact ⟨_,hd,_,he,rfl,rfl,ht,ht'⟩

end Orchard.RealRows

#print axioms Orchard.RealRows.linked.no_mono
#print axioms Orchard.RealRows.mutual_rules
#print axioms Orchard.RealRows.mutual_bound
