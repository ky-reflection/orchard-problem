import research.phase86.Mixed
import research.phase86.AnchorMeasure

namespace OrchardAudit86.Weave
open Finset Orchard Orchard.Dual Orchard.RealRows GP.Arc
open scoped Classical
noncomputable section
variable {S : Finset Point} {p q : Point} {h u : ℕ}

def Arm.other (D : Arm S p q h) : Arm S p (D.d.r (D.j+1)) h where
  d := D.d.flip
  j := D.j
  inside := ⟨D.inside.valid.flip,D.inside.traced.flip,D.inside.bound,rfl⟩
  left := D.left
  right := D.right

def Arm.shrink (D : Arm S p q (h+1)) : Arm S p q h :=
  ⟨D.d,D.j,D.inside,le_trans (Nat.le_succ _) D.left,
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_succ _) _) D.right⟩

theorem two (hs : Spans S) (hh : 3 ≤ h) (ready : Ready S u h p q) :
    ∃ D : Arm S p q (h+1), TwoLines D.d.partners ∧
    ∀ i, Within h i → Nonempty (Arm S (D.Q i) p h) := by
  obtain ⟨D,_,clean,row⟩ := ready
  refine ⟨D,?_,fun i hi => ⟨(row i hi _ (mem_insert_self _ _)).choose⟩⟩
  rcases dichotomy D.inside.valid clean with t|⟨F,f,e,l,hl,n,t,w⟩
  · exact t
  exfalso
  rcases w 0 (by have := D.inside.valid.five; omega) with a|a
  · apply not_mixed hs hh D f e hl n t w a
    intro i hi
    obtain ⟨W,_,b⟩ := row i hi (D.Q i) (by simp)
    exact ⟨W,b⟩
  · apply not_mixed hs hh D.other f e hl n _ (fun i hi => (w i hi).symm) a
    · intro i hi
      obtain ⟨W,_,b⟩ := row i hi (D.R i) (by simp)
      exact ⟨W,b⟩
    change ∀ x ∈ D.d.flip.partners, _
    rwa [Run.partners_flip]

theorem hex (hs : Spans S) (hh : 3 ≤ h) (a : Ready S u h q p) (b : Ready S u h p q) :
    ∃ G : Hex S h, G.P 0 = p ∧ G.Q 0 = q ∧ Nonempty (Axes G) := by
  obtain ⟨D,m,f⟩ := two hs hh a
  obtain ⟨E,n,_⟩ := two hs hh b
  have rows (i) (hi : Within h i) :
      ∃ w : Arm S (D.Q i) q h, i = 0 → TwoLines w.d.partners := by
    by_cases v : i = 0
    · subst i
      rw [D.pivot]
      exact ⟨E.shrink,fun _ => n⟩
    exact ⟨(f _ hi).some,fun e => (v e).elim⟩
  obtain ⟨G,x,y,_,ax⟩ := from_strips hs D m rows
  exact ⟨G,x,y,ax⟩

theorem ordered (hs : Spans S) (u h : ℕ) (hh : 3 ≤ h) :
    Anchor.Ordered S (centers S u h) h := by
  intro p q r reg mem
  have f := (mem_filter.mp mem).2
  have mp : p ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨reg.p_mem,left_mem_line _ _⟩
  have mq : q ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨reg.q_mem,right_mem_line _ _⟩
  obtain ⟨G,x,y,z⟩ := hex hs hh (f _ mq _ mp reg.pq.symm) (f _ mp _ mq reg.pq)
  have g := G.cell (zero h) (zero h) (zero h)
  rw [x,y,zero_add] at g
  exact ⟨G,x,y,g.unique reg,z⟩

#print axioms two
#print axioms hex
#print axioms ordered
end
end OrchardAudit86.Weave
