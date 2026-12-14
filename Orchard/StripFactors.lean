import Orchard.ConicBound

/-!
# Classifying the partners of a five-column strip

On a line plus a conic there are two cases. With the pivot outside
the conic, all partners are on the conic and the pivot is on a line
with at least four originals. With the pivot on the conic, every
central pair meets a fixed line with at least five originals. This
last conclusion controls both the number of partners and their cost.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {S T R : Finset Point} {p : Point} {l m n : Set Point} {Q : Quad}

inductive StripShape (S : Finset Point) (p : Point) (T : Finset Point) : Prop
  | cubic (F : Form ℝ) (h : Supports p T F) (hl : F.noLine)
  | lines (h : TwoLines T)
  | exterior (Q : Quad) (hl : Q.LineFree) (hp : ¬ Q.On p)
      (hh : p ∈ highPoints S) (ht : T ⊆ Q.trace S)
  | interior (Q : Quad) (hl : Q.LineFree) (hp : Q.On p) (l : Set Point)
      (hil : IsLine l) (hr : 5 ≤ (pointsOn S l).card)
      (ht : ∀ q ∈ T, q ∈ l ∨ Q.On q)
      (hit : ∀ q ∈ T, ∀ r ∈ T, Regular S p q r → q ∈ l ∨ r ∈ l)

namespace StripPath

private def Avoiding (S : Finset Point) (p : Point) (T R : Finset Point) :=
  ∀ r ∈ R, r ≠ p → ∀ l : Set Point, IsLine l → p ∈ l →
    ∃ q ∈ T, ∃ s ∈ T, q ∉ l ∧ s ∉ l ∧ Regular S r q s

private theorem forces_line (hr : R ⊆ S) (hc : 4 ≤ R.card)
    (hw : ∀ r ∈ R, r ∈ l) : 4 ≤ (pointsOn S l).card :=
  hc.trans (card_le_card fun r h => mem_pointsOn.mpr ⟨hr h,hw r h⟩)

/-- Away from a possible central direction on l there are at least
    eight partners. Both remaining factors must carry four originals. -/
private theorem other_large (h : StripPath S p T) (hl : IsLine l) (hp : p ∈ l)
    (hn : IsLine n) (ht : ∀ q ∈ T, q ∈ l ∨ q ∈ m ∨ q ∈ n) :
    4 ≤ (pointsOn S m).card := by
  let A := T \ pointsOn T l
  have hs : A ⊆ T := sdiff_subset
  have hb : 8 ≤ A.card := h.outside_eight hl hp
  have ho (q : Point) (hq : q ∈ A) : q ∉ l :=
    fun hm => (mem_sdiff.mp hq).2 (mem_pointsOn.mpr ⟨hs hq,hm⟩)
  have hu : A ⊆ pointsOn S m ∪ pointsOn S n := by
    intro q hq
    have hq' := (mem_erase.mp (h.subset (hs hq))).2
    apply mem_union.mpr
    exact ((ht q (hs hq)).resolve_left (ho q hq)).imp
      (fun h => mem_pointsOn.mpr ⟨hq',h⟩) (fun h => mem_pointsOn.mpr ⟨hq',h⟩)
  by_contra hm
  have hu' := (card_le_card hu).trans (card_union_le _ _)
  have hbig : 4 ≤ (pointsOn S n).card := by omega
  have he := h.pair_bound hs m (by
    intro q hq r hr hqr
    by_cases hqm : q ∈ m
    · exact Or.inl hqm
    have hqn := ((ht q (hs hq)).resolve_left (ho q hq)).resolve_left hqm
    have hrl : r ∉ l := fun h' => ho q hq (hqr.swap_last.through hl hp h').2
    exact Or.inr (((ht r hr).resolve_left hrl).resolve_right
      (hqr.swap.swap_last.avoids hn hbig hqn)))
  omega

private theorem three_lines (h : StripPath S p T) (hr : R ⊆ S) (hc : 4 ≤ R.card)
    (ha : Avoiding S p T R) (hl : IsLine l) (hm : IsLine m) (hn : IsLine n) (hp : p ∈ l)
    (ht : ∀ q ∈ T, q ∈ l ∨ q ∈ m ∨ q ∈ n)
    (hw : ∀ q ∈ R, q ∈ l ∨ q ∈ m ∨ q ∈ n) : TwoLines T := by
  have hm' := h.other_large hl hp hn ht
  have hn' := h.other_large (m := n) hl hp hm (fun q hq => (ht q hq).imp_right Or.symm)
  have hbig : 4 ≤ (pointsOn S l).card := by
    apply forces_line hr hc
    intro r hR
    by_contra hrl
    obtain ⟨q,hq,s,hs,hql,hsl,hreg⟩ := ha r hR (fun he => hrl (he.symm ▸ hp)) l hl hp
    have hqm := (ht q hq).resolve_left hql
    have hsm := (ht s hs).resolve_left hsl
    rcases (hw r hR).resolve_left hrl with hrm | hrn
    · have hqn := hqm.resolve_left (hreg.avoids hm hm' hrm)
      have hsn := hsm.resolve_left (hreg.swap_last.avoids hm hm' hrm)
      exact hreg.swap.swap_last.avoids hn hn' hqn hsn
    · have hqm' := hqm.resolve_right (hreg.avoids hn hn' hrn)
      have hsm' := hsm.resolve_right (hreg.swap_last.avoids hn hn' hrn)
      exact hreg.swap.swap_last.avoids hm hm' hqm' hsm'
  exact ⟨m,n,hm,hn,fun q hq => (ht q hq).resolve_left (h.avoids hl hp hbig q hq)⟩

private theorem conic (h : StripPath S p T) (hp : p ∈ R) (hr : R ⊆ S) (hc : 4 ≤ R.card)
    (ha : Avoiding S p T R) (hl : IsLine l) (hf : Q.LineFree)
    (ht : ∀ q ∈ T, q ∈ l ∨ Q.On q) (hw : ∀ q ∈ R, q ∈ l ∨ Q.On q) :
    StripShape S p T := by
  by_cases hon : Q.On p
  · have hit : ∀ q ∈ T, ∀ r ∈ T, Regular S p q r → q ∈ l ∨ r ∈ l := by
      intro q hq r hr hqr
      rcases ht q hq with hq' | hq'
      · exact Or.inl hq'
      · exact Or.inr ((ht r hr).resolve_right (hf.regular hqr hon hq'))
    have hb := h.pair_bound (Subset.refl T) l hit
    exact .interior Q hf hon l hl (by have := h.size; omega) ht hit
  · have hpl := (hw p hp).resolve_right hon
    have hbig : 4 ≤ (pointsOn S l).card := by
      apply forces_line hr hc
      intro r hR
      by_contra hrl
      obtain ⟨q,hq,s,hs,hql,hsl,hreg⟩ := ha r hR (fun he => hrl (he.symm ▸ hpl)) l hl hpl
      exact hf.regular hreg ((hw r hR).resolve_left hrl)
        ((ht q hq).resolve_left hql) ((ht s hs).resolve_left hsl)
    refine .exterior Q hf hon (high_mem hl hbig (hr hp) hpl) ?_
    intro q hq
    exact Quad.mem_trace.mpr ⟨(mem_erase.mp (h.subset hq)).2,
      (ht q hq).resolve_left (h.avoids hl hpl hbig q hq)⟩

theorem classify (h : StripPath S p T) : StripShape S p T := by
  obtain ⟨R,F,hp,hr,hc,hf,hw,ha⟩ := h.seed
  by_cases hfree : F.noLine
  · exact .cubic F hf hfree
  obtain ⟨l,Q,hl,hQ,he⟩ := line_component hf.1 hfree
  have ht q hq := he q (hf.2.2 q hq)
  have hs q hq := he q (hw q hq)
  by_cases hq : Q.LineFree
  · exact h.conic hp hr hc ha hl hq ht hs
  obtain ⟨m,n,hm,hn,hu⟩ := Quad.split hQ hq
  have ht' q hq := (ht q hq).imp_right (hu q)
  have hs' q hq := (hs q hq).imp_right (hu q)
  apply StripShape.lines
  rcases hs' p hp with hpl | hpm | hpn
  · exact h.three_lines hr hc ha hl hm hn hpl ht' hs'
  · apply h.three_lines hr hc ha hm hl hn hpm
    · intro q h
      exact (ht' q h).elim (fun e => Or.inr (Or.inl e))
        (fun e => e.imp_right Or.inr)
    · intro q h
      exact (hs' q h).elim (fun e => Or.inr (Or.inl e))
        (fun e => e.imp_right Or.inr)
  · apply h.three_lines hr hc ha hn hl hm hpn
    · intro q h
      exact (ht' q h).elim (fun e => Or.inr (Or.inl e))
        (fun e => e.symm.imp_right Or.inr)
    · intro q h
      exact (hs' q h).elim (fun e => Or.inr (Or.inl e))
        (fun e => e.symm.imp_right Or.inr)

end StripPath
end Orchard.RealRows

#print axioms Orchard.RealRows.StripPath.classify
