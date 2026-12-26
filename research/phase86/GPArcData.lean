import research.phase86.GPST
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

/-- Only the endpoints and the track are used. Interior times need not
    correspond to curve hits. -/
structure Family (ι : Type*) where
  arcs : Finset ι
  left : ι → ℕ
  right : ι → ℕ
  track : ι → ℕ

variable {ι : Type*} {F : Finset (Finset Point)} {n v l M : ℕ}

def samplesAt (w : ParamRanking F n v l M) (c i : ℕ) :=
  i < n ∧ w.base i ≤ w.rank c i ∧ w.rank c i ≤ w.base i + w.width i

structure Witness (w : ParamRanking F n v l M) (a : Family ι) (A P : ℕ) : Prop where
  valid : ∀ e ∈ a.arcs, a.track e ∈ w.tracks
  ordered : ∀ e ∈ a.arcs, a.left e < a.right e
  first : ∀ e ∈ a.arcs, samplesAt w (a.track e) (a.left e)
  last : ∀ e ∈ a.arcs, samplesAt w (a.track e) (a.right e)
  load : ∀ c t, (a.arcs.filter fun e => a.track e = c ∧
    a.left e ≤ t ∧ t ≤ a.right e).card ≤ A
  pairs : ∀ i j, (a.arcs.filter fun e => a.left e = i ∧ a.right e = j).card ≤ P

abbrev Ranked (S : Finset Point) (G : Finset (Finset Point)) :=
  ParamRanking G S.card (∑ X ∈ G, X.card) (3*G.card) (594*G.card^2)

def Coverage (S : Finset Point) (F : Finset (Finset Point))
    (r : Finset Point → ℕ) (A P : ℕ) : Prop :=
  ∀ G ⊆ F, ∃ (w : Ranked S G) (a : Family (Finset Point × Point)),
    Witness w a A P ∧ (∑ X ∈ G, r X) ≤ a.arcs.card


def origins (F : Finset (Finset Point)) (start : Finset Point → Finset Point) :=
  F.biUnion (fun X => (start X).image (fun p => (X,p)))

structure Packets (S : Finset Point) (F : Finset (Finset Point))
    (start : Finset Point → Finset Point) (Q : Finset Point → Point → Finset Point)
    (A P : ℕ) : Prop where
  support : ∀ X ∈ F, Support S X
  many : ∀ X ∈ F, ∀ p ∈ start X, 4 ≤ (Q X p).card
  subset : ∀ X ∈ F, ∀ p ∈ start X, Q X p ⊆ X
  separate : ∀ X ∈ F, ∀ p ∈ start X, Set.InjOn (fun a : Point => a.1) ↑(Q X p)
  load : ∀ X ∈ F, ∀ z : ℝ, ((start X).filter fun p =>
      ∃ a ∈ Q X p, ∃ b ∈ Q X p, a.1 ≤ z ∧ z ≤ b.1).card ≤ A
  pairs : ∀ a b : Point, a.1 < b.1 →
      ((origins F start).filter fun e => a ∈ Q e.1 e.2 ∧ b ∈ Q e.1 e.2).card ≤ P

#print axioms samplesAt
#print axioms origins
#print axioms Coverage
end
end OrchardAudit86.GP.Arc
