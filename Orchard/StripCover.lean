import Orchard.ConicCover
import Orchard.CubicUpper

/-!
# The infinite tail from charged paths

Only the incidence paths and their total charge remain as input. In
the line-plus-conic case with the pivot on the conic the pair bound
gives the numerical alternative directly. It does not require the
partners themselves to lie on two lines.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows.System

variable {S : Finset Point} (c : System S)

theorem cover_of_paths (hv : Violates S) (hn : 7 ≤ S.card)
    (hb : c.Budget) (hc : c.Paths) :
    OrchardTail.Cover c.pivots S.card (maxLine S) (linesOfSize S 4).card (richCost S) where
  size := by rw [length_pivots]
  line := ⟨by omega,hv.maxLine_cap hn⟩
  high := ⟨by omega,by omega⟩
  budget := hb
  covers := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := c.mem_pivots.mp hv
    exact c.covers hp
  strips := by
    intro v hm s hs
    obtain ⟨p,hp,rfl⟩ := c.mem_pivots.mp hm
    obtain ⟨T,hT,rfl⟩ := c.mem_sizes.mp hs
    have h := hc p hp T hT
    have hn' : 2 ≤ S.card := by omega
    rcases h.classify with ⟨F,hF,hl⟩ | hlines | ⟨Q,hQ,_,_,ht⟩ | ⟨_,_,_,l,hl,_,_,hit⟩
    · exact Or.inr (Or.inl ⟨(zeroSet S F).card,Int.ofNat_lt.mpr (hF.card_lt hp h.subset),
        c.cubic hF.1 hl (c.tested hv p hp T hT F hF hl)⟩)
    · have := hlines.card_le hn' (h.subset.trans (Finset.erase_subset _ _))
      exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨(Q.trace S).card,Int.ofNat_le.mpr (Finset.card_le_card ht),
        c.conic hc hv hQ⟩)
    · have := h.pair_bound (Finset.Subset.refl T) l hit
      have := line_le_max hn' hl
      exact Or.inl (by omega)

theorem tail_of_paths (hv : Violates S) (hn : 809 ≤ S.card)
    (hb : c.Budget) (hc : c.Paths) : OrchardRange.TailInput S.card :=
  (c.cover_of_paths hv (by omega) hb hc).tail (by omega)

theorem upper_of_paths (hn : 1400 ≤ S.card) (hb : c.Budget) (hc : c.Paths) :
    triples S ≤ formula S.card := by
  by_contra h
  exact (c.cover_of_paths (not_le.mp h) (by omega) hb hc).exclude (by omega)

end Orchard.RealRows.System

#print axioms Orchard.RealRows.System.cover_of_paths
#print axioms Orchard.RealRows.System.tail_of_paths
#print axioms Orchard.RealRows.System.upper_of_paths
