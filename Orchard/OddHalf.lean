import Orchard.BlockingMoments

/-!
# Strictly more than half as many ordinary lines in odd size

For at least nine odd originals with no high line, the half bound
would force a perfectly blocked arc. The moment obstruction excludes
this equality. At nineteen points the earlier candidate analysis also
rules out high lines, so the resulting triple bound is unconditional.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Small

variable {S : Finset Point} {m : ℕ}

theorem strict_arc_bound (hn : S.card = 2*m+3) (hm : 3 ≤ m)
    (ha : ArcSet (isolated S)) : (isolated S).card ≤ m+1 := by
  have hc := isolated_arc_bound hn ha
  by_contra! hi
  obtain ⟨f,hf⟩ := isolated_blocking ha (by omega)
  have := hf.size
  exact hf.impossible (by omega)

theorem ordinary_half_odd_strict (hn : S.card = 2*m+3) (hm : 3 ≤ m)
    (hh : highLines S = ∅) : m+2 ≤ (ordinaryLines S).card := by
  by_contra! ho
  have ha := isolated_arc hn (by omega) hh (by omega)
  have := strict_arc_bound hn hm ha
  have hi := odd_heavy_count (S := S) (by omega)
  rw [defects_eq_ordinary hh] at hi
  omega

theorem upper_19_53 (hn : S.card = 19) : triples S ≤ 53 := by
  by_contra! ht
  obtain ⟨ha,hc⟩ := arc_19_54 hn ht
  have := strict_arc_bound (m := 8) hn (by decide) ha
  omega

theorem isolated_17_42 (hn : S.card = 17) (ht : 42 ≤ triples S) :
    ArcSet (isolated S) ∧ 7 ≤ (isolated S).card ∧ (isolated S).card ≤ 8 := by
  obtain ⟨ha,hc,_⟩ := arc_17_42 hn ht
  exact ⟨ha,hc,strict_arc_bound (m := 7) hn (by decide) ha⟩

theorem remaining_19 (hn : S.card = 19) (ht : 53 ≤ triples S) :
    highLines S = ∅ ∧ triples S = 53 ∧ (ordinaryLines S).card = 12 ∧
      7 ≤ (isolated S).card := by
  obtain ⟨hh,h⟩ := candidates_19 hn ht
  have := upper_19_53 hn
  exact ⟨hh,by omega⟩

end Orchard.Small

#print axioms Orchard.Small.strict_arc_bound
#print axioms Orchard.Small.ordinary_half_odd_strict
#print axioms Orchard.Small.upper_19_53
#print axioms Orchard.Small.isolated_17_42
#print axioms Orchard.Small.remaining_19
