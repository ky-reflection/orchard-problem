import Orchard.StripSeeds
import Orchard.StripCover

/-!
# A common strip system for all pivots

The single input list at a pivot determines both the tested supports
and the expense charged to that pivot. The count is the length of the
list, including repetitions. The omission count is computed from the
union of the partner sets.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns

variable {S : Finset Point} (c : ArrangementRuns S)

theorem path {p : Point} (hp : p ∈ S) {T : Finset Point}
    (ht : T ∈ (c.runs p).map Run.partners) : StripPath S p T := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  exact (c.valid p hp d hd).path

def system : System S where
  strips p := (c.runs p).map Run.partners
  partners _ hp _ ht := (c.path hp ht).subset
  supported _ hp _ ht := by
    obtain ⟨_,F,_,_,_,hf,_⟩ := (c.path hp ht).seed
    exact ⟨F,hf⟩

theorem paths : c.system.Paths := fun _ hp _ ht => c.path hp ht

theorem charge (p : Point) :
    (c.system.pivot p).charge = 8 * ((c.runs p).length : ℤ) +
      (S.erase p \ System.union ((c.runs p).map Run.partners)).card := by
  rw [OrchardTail.Pivot.charge,System.count,System.holes_card]
  simp only [system,List.length_map,System.holes,System.covered]

theorem cover (hv : Violates S) (hn : 7 ≤ S.card) (hb : c.system.Budget) :
    OrchardTail.Cover c.system.pivots S.card (maxLine S) (linesOfSize S 4).card (richCost S) :=
  c.system.cover_of_paths hv hn hb c.paths

theorem tail (hv : Violates S) (hn : 809 ≤ S.card) (hb : c.system.Budget) :
    OrchardRange.TailInput S.card := c.system.tail_of_paths hv hn hb c.paths

theorem upper (hn : 1400 ≤ S.card) (hb : c.system.Budget) : triples S ≤ formula S.card :=
  c.system.upper_of_paths hn hb c.paths

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.paths
#print axioms Orchard.RealRows.ArrangementRuns.charge
#print axioms Orchard.RealRows.ArrangementRuns.cover
#print axioms Orchard.RealRows.ArrangementRuns.tail
#print axioms Orchard.RealRows.ArrangementRuns.upper
