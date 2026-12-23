import triples.orchard_all
import triples.orchard_reserve

/- Incidence bills for the finite range, independent of the box and mesh
   certificates for sizes below 282. -/
namespace OrchardIncidence
open OrchardRange

def late (n : Int) : Prop :=
  ∃ A : Nat, A ≤ (covering n).cap ∧
    Bills n (fun ps b => ps = profiles ∧ b ∈ bands ∧
      eligible (covering n) (index (covering n) A) b = true)

theorem finite_input {n : Int} (h : late n) : FiniteInput n := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨T,c,ht,hc,hf⟩ := paid he
  exact ⟨A,T,c,hA,ht,hc,fun b hm hb => hf _ _ ⟨rfl,hm,hb⟩⟩

end OrchardIncidence
