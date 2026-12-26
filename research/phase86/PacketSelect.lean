import research.phase86.PacketChain
import research.phase86.GPClean
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section
variable {T X S : Finset Point} {k m L : ℕ} {f : Point → ℝ} {up : Bool}
    {z p : Point} {R : Point → ℕ} {D : Finset ℝ}

def between (a b t : ℝ) := (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a)
def inBox (f : Point → ℝ) (a b r : Point) :=
  a.1 ≤ r.1 ∧ r.1 ≤ b.1 ∧ between (f a) (f b) (f r)

def Plenty (T : Finset Point) (f : Point → ℝ) (Q : Finset Point) (k : ℕ) : Prop :=
  Q ⊆ T ∧ 4 ≤ Q.card ∧
  ∀ a ∈ Q, ∀ b ∈ Q, a.1 < b.1 → k ≤ (T.filter (inBox f a b)).card

theorem Ladder.select (h : Ladder T f up k (2^3)) (hk : 1 ≤ k) :
    ∃ Q, Plenty T f Q k := by
  obtain ⟨F,hF,order⟩ := h
  norm_num at hF order
  have pick (i : ℕ) : ∃ p : Point, i < 4 → p ∈ F (2*i) := by
    by_cases hi : i < 4
    · obtain ⟨p,hp⟩ := card_pos.mp (hk.trans (hF (2*i) (by omega)).2)
      exact ⟨p,fun _ => hp⟩
    exact ⟨(0,0),fun e => (hi e).elim⟩
  choose v hv using pick
  have inc (i j) (h : i < j) (l : j < 4) : (v i).1 < (v j).1 :=
    (order (2*i) (2*j) (by omega) (by omega) _ (hv i (h.trans l)) _ (hv j l)).1
  refine ⟨(range 4).image v,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have e := mem_range.mp hi
    exact (hF (2*i) (by omega)).1 (hv i e)
  · rw [card_image_iff.mpr,card_range]
    intro i hi j hj e
    rcases lt_trichotomy i j with p|p|p
    · exact ((inc i j p (mem_range.mp hj)).ne (congrArg Prod.fst e)).elim
    · exact p
    exact ((inc j i p (mem_range.mp hi)).ne (congrArg Prod.fst e.symm)).elim
  intro a ha b hb e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have l := mem_range.mp hi
  have r := mem_range.mp hj
  have ij : i < j := by
    rcases lt_trichotomy i j with a|a|a
    · exact a
    · exact False.elim (e.ne (congrArg (fun t => (v t).1) a))
    exact False.elim (e.not_ge (inc j i a l).le)
  have b := hF (2*i+1) (by omega)
  apply b.2.trans
  apply card_le_card
  intro t ht
  obtain ⟨x,s⟩ := order (2*i) (2*i+1) (by omega) (by omega) _ (hv i l) _ ht
  obtain ⟨y,u⟩ := order (2*i+1) (2*j) (by omega) (by omega) _ ht _ (hv j r)
  refine mem_filter.mpr ⟨b.1 ht,x.le,y.le,?_⟩
  cases up
  · exact .inr ⟨le_of_lt u,le_of_lt s⟩
  exact .inl ⟨le_of_lt s,le_of_lt u⟩

theorem Block.sectionOf (h : Block R X p z D m L T) (slots : Slots X R) : Section T :=
  (slots.sectionAt (R p)).subset fun _ hu => mem_filter.mpr ⟨h.sub hu,h.slot _ hu⟩

theorem Block.select (h : Block R X p z D (10^6*k) L T) (slots : Slots X R)
    (hx : X ⊆ S) (clean : Clean S z D) (hk : 1 ≤ k) :
    ∃ Q, Plenty T (radial z) Q k := by
  have a : TwiceAtMost T abscissa := by
    intro t
    refine le_trans (card_le_one.mpr ?_) (by decide : 1 ≤ 2)
    intro u hu v hv
    exact (h.sectionOf slots).inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have b : TwiceAtMost T (radial z) := by
    intro t
    by_cases ht : t ∈ D
    · apply le_trans _ (clean.sparse t ht)
      apply card_le_card
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hx (h.sub hu),?_,he⟩
      obtain ⟨right,hside⟩ := h.side
      specialize hside u hu
      unfold sameSide at hside
      split at hside
      · exact hside.ne'
      exact hside.ne
    have e : (T.filter fun p => radial z p = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      exact ht (e ▸ h.angles u m)
    rw [e,card_empty]
    decide
  rcases monotone_boxes (k := k) a b 3 3 (by rw [h.size]; omega) with e|e <;> exact e.select hk

#print axioms Ladder.select
#print axioms Block.select
end
end OrchardAudit86.GP.Arc
