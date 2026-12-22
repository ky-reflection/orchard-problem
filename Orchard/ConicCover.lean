import Orchard.StripFactors

/-!
# The conic estimates for a single real strip system

The same list of strips is used for every test conic. At interior
pivots remove partners whose unique mates are on rich lines. At clean
exterior pivots test all points of the conic. In either case a strip
contains at most six of the tested points.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardTail (Pivot)

variable {S T A B : Finset Point} {p : Point} {Q : Quad}

theorem StripPath.conic_intersection (h : StripPath S p T) (hq : Q.LineFree)
    (ha : A ⊆ Q.trace S)
    (hp : (¬ Q.On p ∧ p ∉ highPoints S) ∨ (Q.On p ∧ A ⊆ unexceptional S p (Q.trace S))) :
    (A ∩ T).card ≤ 6 := by
  have hon q (hm : q ∈ A ∩ T) : Q.On q := (Quad.mem_trace.mp (ha (mem_inter.mp hm).1)).2
  have ht q (hm : q ∈ A ∩ T) : q ∈ T := (mem_inter.mp hm).2
  rcases h.classify with ⟨F,hF,hl⟩ | ⟨l,m,hl,hm,hu⟩ | ⟨P,hP,hp',hh,hs⟩ |
      ⟨P,hP,hp',l,hl,hr,hs,hit⟩
  · exact Quad.six hF.1 hl hq.nonzero (fun q hm => ⟨hF.2.2 q (ht q hm),hon q hm⟩)
  · exact (hq.two_lines hl hm hon (fun q hx => hu q (ht q hx))).trans (by decide)
  · rcases hp with ⟨_,hh'⟩ | ⟨hpq,_⟩
    · exact (hh' hh).elim
    · exact (hq.common_le_four hP ⟨p,fun he => hp' (he.mpr hpq)⟩
        (A := A ∩ T) (fun q hm => ⟨hon q hm,(Quad.mem_trace.mp (hs (ht q hm))).2⟩)).trans
        (by decide)
  · rcases hp with ⟨hpq,_⟩ | ⟨_,ha'⟩
    · exact hq.line_and_conic hP hl ⟨p,fun he => hpq (he.mp hp')⟩ hon
        (fun q hm => hs q (ht q hm))
    · apply (hq.line_le_two hl hon ?_).trans (by decide)
      intro q hm
      obtain ⟨r,hr',hreg⟩ := h.pairs q (ht q hm)
      apply (hit q (ht q hm) r hr' hreg).resolve_right
      intro hrl
      exact (mem_filter.mp (ha' (mem_inter.mp hm).1)).2
        ⟨r,rich_mem hl hr hreg.r_mem hrl,hreg⟩

namespace System

variable (c : System S)

theorem charge_conic (hc : c.Paths) (hq : Q.LineFree) (hs : p ∈ S)
    (he : A ⊆ S.erase p) (ha : A ⊆ Q.trace S)
    (hp : (¬ Q.On p ∧ p ∉ highPoints S) ∨ (Q.On p ∧ A ⊆ unexceptional S p (Q.trace S))) :
    (A.card : ℤ) ≤ (c.pivot p).charge := by
  have ht := OrchardLosses.total_le (c.strips p)
    (f := fun T => ((A ∩ T).card : ℤ)) (g := fun _ => 8) (by
      intro T ht
      have := (hc p hs T ht).conic_intersection hq ha hp
      omega)
  rw [OrchardLosses.total_const] at ht
  rw [Pivot.charge,count]
  have := c.charge_subset he
  omega

theorem exterior_conic (hc : c.Paths) (hq : Q.LineFree)
    (hp : p ∈ (S \ Q.trace S) \ highPoints S) :
    ((Q.trace S).card : ℤ) ≤ (c.pivot p).charge := by
  obtain ⟨h',hh⟩ := mem_sdiff.mp hp
  obtain ⟨hs,hn⟩ := mem_sdiff.mp h'
  apply c.charge_conic hc hq hs _ (Finset.Subset.refl _)
    (Or.inl ⟨fun h => hn (Quad.mem_trace.mpr ⟨hs,h⟩),hh⟩)
  intro q hq
  exact mem_erase.mpr ⟨fun he => hn (he ▸ hq),Q.trace_subset S hq⟩

theorem interior_conic (hc : c.Paths) (hq : Q.LineFree) (hp : p ∈ Q.trace S) :
    2 * ((Q.trace S).card : ℤ) - 2 - richCost S ≤ 2 * (c.pivot p).charge := by
  let A := unexceptional S p (Q.trace S)
  have ha : A ⊆ (Q.trace S).erase p := filter_subset _ _
  have hs : A ⊆ S.erase p := by
    intro q hq
    obtain ⟨hne,hm⟩ := mem_erase.mp (ha hq)
    exact mem_erase.mpr ⟨hne,Q.trace_subset S hm⟩
  obtain ⟨h₁,h₂⟩ := Quad.mem_trace.mp hp
  have := c.charge_conic hc hq h₁ hs (ha.trans (erase_subset _ _))
    (Or.inr ⟨h₂,Finset.Subset.refl _⟩)
  dsimp only [A] at this
  have := unexceptional_bound p S (Q.trace S)
  omega

private theorem partition_list (h : A ⊆ B) : B.toList.Perm (A.toList ++ (B \ A).toList) := by
  apply (List.perm_ext_iff_of_nodup B.nodup_toList ?_).mpr
  · intro q
    simp only [mem_toList,List.mem_append,mem_sdiff]
    exact ⟨fun hb => (em _).imp_right (And.intro hb),fun hm => hm.elim (fun ha => h ha) And.left⟩
  · refine List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩
    intro q hq r hr he
    subst r
    exact (mem_sdiff.mp (mem_toList.mp hr)).2 (mem_toList.mp hq)

theorem conic (hc : c.Paths) (hv : Violates S) (hq : Q.LineFree) :
    OrchardTail.Conic c.pivots S.card (Q.trace S).card (linesOfSize S 4).card (richCost S) := by
  have hu := hq.rough hv
  refine ⟨by omega,?_⟩
  intro _
  let I := Q.trace S
  let B := S \ I
  let O := B \ highPoints S
  let R := B \ O
  refine ⟨I.toList.map c.pivot,O.toList.map c.pivot,R.toList.map c.pivot,?_,?_,?_,?_,?_⟩
  · have h₁ : S.toList.Perm (I.toList ++ B.toList) := partition_list (Q.trace_subset S)
    have h₂ : B.toList.Perm (O.toList ++ R.toList) := partition_list sdiff_subset
    rw [pivots,← List.map_append,← List.map_append,List.append_assoc]
    exact (h₁.trans (h₂.append_left _)).map _
  · rw [List.length_map,length_toList]
  · rw [List.length_map,length_toList]
    have h₁ : B.card + I.card = S.card := card_sdiff_add_card_eq_card (Q.trace_subset S)
    dsimp only [I] at h₁
    have h₂ : O.card + (B ∩ highPoints S).card = B.card :=
      card_sdiff_add_card_inter B (highPoints S)
    have h₃ := card_le_card (inter_subset_right (s₁ := B) (s₂ := highPoints S))
    have h₄ := highPoints_bound S
    omega
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact c.interior_conic hc hq (mem_toList.mp hp)
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact c.exterior_conic hc hq (mem_toList.mp hp)

end System
end Orchard.RealRows

#print axioms Orchard.RealRows.StripPath.conic_intersection
#print axioms Orchard.RealRows.System.exterior_conic
#print axioms Orchard.RealRows.System.interior_conic
#print axioms Orchard.RealRows.System.conic
