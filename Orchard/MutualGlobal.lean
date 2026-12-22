import Orchard.MutualSupport

/-!
# Global mutual pairs from real strips

The test for a pair examines only its two strips. Both crossings
are interior, at least one is deep, and at least one strip has
a clean pivot and more columns than the maximum collinearity.
The two qualifications can occur on opposite strips.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {L : Finset (Point × Run)} {E : Finset (Point × Point)}
  {p q : Point} {d e : Run} {a z : ℕ} {t : Point × Point}

theorem Run.Valid.spans (h : d.Valid S p) : Spans S := by
  have := h.five
  have ha := h.central 0 (by omega)
  have hb := h.central 1 (by omega)
  exact ⟨_,ha.p_mem,_,ha.q_mem,_,hb.q_mem,ha.pq,h.away (by omega) (by omega) (by decide)⟩

def StrongPair (S : Finset Point) (L : Finset (Point × Run)) (t : Point × Point) : Prop :=
  ∃ d e, (t.1,d) ∈ L ∧ (t.2,e) ∈ L ∧ Crossed S t.1 t.2 d e ∧
    (d.Long S t.1 ∨ e.Long S t.2)

def strongPairs (S : Finset Point) (L : Finset (Point × Run)) :=
  (S ×ˢ S).filter (StrongPair S L)

namespace StrongPair

theorem of_deep (hd : (p,d) ∈ L) (he : (q,e) ∈ L)
    (hi : d.Deep S p q) (hj : e.Inside S q p)
    (hl : d.Long S p ∨ e.Long S q) : StrongPair S L (p,q) :=
  ⟨d,e,hd,he,Crossed.of_deep hi hj,hl⟩

variable (h : StrongPair S L t)
include h

theorem swap : StrongPair S L t.swap := by
  obtain ⟨d,e,hd,he,hc,hl⟩ := h
  exact ⟨e,d,he,hd,hc.swap,hl.symm⟩

theorem spans : Spans S := by
  obtain ⟨_,_,_,_,hc,_⟩ := h
  exact hc.inside.valid.spans

theorem labelled : ∃ W ∈ labels S 10, Reciprocal S (onLabel S L W) t := by
  obtain ⟨d,e,hd,he,hc,hl⟩ := h
  have hs := hc.inside.valid.spans
  exact hc.labelled hs hd he (hl.imp (hc.inside.valid.free hs.two)
    (hc.swap.inside.valid.free hs.two))

theorem mem : t ∈ strongPairs S L := by
  refine mem_filter.mpr ⟨?_,h⟩
  obtain ⟨_,_,_,_,hc,_⟩ := h
  obtain ⟨_,_,hi⟩ := hc.inside
  exact mem_product.mpr ⟨hi.regular.p_mem,hi.regular.q_mem⟩

end StrongPair

theorem strong_bill (hw : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card < S.card)
    (he : ∀ t ∈ E, StrongPair S L t) (z : ℕ) :
    3*E.card ≤ 2*z*L.card + ∑ W ∈ labels S z, margin z W.card := by
  rcases E.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  exact mutual_bill (he t ht).spans hw (fun t h => (he t h).labelled) z

theorem strong_bound (hn : a < S.card)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a)
    (he : ∀ t ∈ E, StrongPair S L t) :
    3*E.card ≤ 2*a*L.card := by
  have hh := strong_bill (fun F hf hl => lt_of_le_of_lt (hb F hf hl) hn) he a
  have hz : ∑ W ∈ labels S a, margin a W.card = 0 := by
    refine sum_eq_zero ?_
    intro W hw
    obtain ⟨F,hf,rfl⟩ := mem_labels.mp hw
    exact margin_zero (hb F hf.1 hf.2.1)
  rwa [hz,add_zero] at hh

theorem strong_population (hn : a < S.card) (hz : 9*S.card ≤ z^2) (ha : a ≤ z+18)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a)
    (he : ∀ t ∈ E, StrongPair S L t) :
    3*E.card ≤ 2*z*L.card+(2*a+(a-z-2))*(S.card/2) := by
  rcases E.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  exact mutual_population (he t ht).spans hn hz ha hb (fun t h => (he t h).labelled)

theorem strongPairs_population (hn : a < S.card) (hz : 9*S.card ≤ z^2) (ha : a ≤ z+18)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a)
    (L : Finset (Point × Run)) :
    3*(strongPairs S L).card ≤ 2*z*L.card+(2*a+(a-z-2))*(S.card/2) :=
  strong_population hn hz ha hb (fun _ h => (mem_filter.mp h).2)

end Orchard.RealRows

#print axioms Orchard.RealRows.StrongPair.labelled
#print axioms Orchard.RealRows.strong_bill
#print axioms Orchard.RealRows.strong_bound
#print axioms Orchard.RealRows.strongPairs_population
