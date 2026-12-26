import research.phase86.AnchorFrameRows
import research.phase86.AnchorCycle

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo Hole
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q z : Point}

theorem calibrated_unit {G : Tiny S} {E : Atlas S} (h : Calibrated G E)
    (old : Original S V₀ G) : (E.C .xy).Full 0 0 V₀ := by
  obtain ⟨p,q,r,e,f,k⟩ := h
  obtain ⟨d,_,std⟩ := (E.C .xy).arithmetic G 0 0 ⟨p,q,e,f⟩ r
  have he := (std.2.2.2 1 (by decide)).1
  have eq : d = 1 := by
    have b := congrArg Label.c (he.symm.trans k)
    simpa [vert] using b
  exact ⟨G,old,d,.inl eq,std⟩

theorem unit_rotate {C D : Gauge S} (e : Transition C D)
    {x y : ℝ} (h : C.Full x y V₀) : D.Full y (-(x+y)) V₀ := by
  obtain ⟨G,old,d,u,std⟩ := h
  obtain ⟨a,b,c,f⟩ := std
  have eq : line (G.P 0) (G.Q 0) = line (G.Q 0) (G.R 0) :=
    line_unique (reg0 G).isLine (right_mem_line _ _) (reg0 G).col (reg0 G).qr
  have old' : Original S V₀ G.rotate := by
    change line (G.Q 0) (G.R 0) ∈ V₀
    rw [← eq]; exact old
  refine ⟨G.rotate,old',d,u,b.trans e.q,c.trans e.r,a.trans e.p,?_⟩
  intro i hi
  obtain ⟨ex,ey,ez⟩ := f i hi
  refine ⟨e.y _ (tiny_Q G hi) _ ey,?_,?_⟩
  · exact (e.z _ (tiny_R G hi) _ ez).trans (congrArg horiz (by ring))
  · exact (e.x _ (tiny_P G hi) _ ex).trans (congrArg APGeo.diag (by ring))

theorem rot_next (r : Rot) (u : Pt) :
    xval (cycle r) u = yval r u ∧ yval (cycle r) u = -(xval r u + yval r u) := by
  cases r <;> simp [cycle,xval,yval,first,second,coord]; ring

theorem rotate_all (s t : Rot) (P : Rot → Prop)
    (step : ∀ r, P r → P (cycle r)) (h : P s) : P t := by
  have k := step s h
  have m := step (cycle s) k
  cases s <;> cases t <;> first | exact h | exact k | exact m

namespace Atlas
variable (E : Atlas S) (u : Pt) (r : Rot)

def active (p : Point) : Prop :=
  (E.C r).F.lab p = vert (xval r u) ∨ (E.C r).F.lab p = horiz (yval r u) ∨
  (E.C r).F.lab p = APGeo.diag (xval r u + yval r u)

def pair (p q : Point) :=
  p ∈ S ∧ q ∈ S ∧ (E.C r).F.lab p = vert (xval r u) ∧
    (E.C r).F.lab q = horiz (yval r u)

theorem active_all (s : Rot) (hp : p ∈ S) (e : E.active u r p) : E.active u s p := by
  refine rotate_all r s (fun t => E.active u t p) (fun t h => ?_) e
  obtain ⟨a,b⟩ := rot_next t u
  unfold active
  rw [a,b]
  rcases h with h|h|h
  · exact .inr (.inr (((E.next t).x p hp _ h).trans (congrArg APGeo.diag (by ring))))
  · exact .inl ((E.next t).y p hp _ h)
  exact .inr (.inl ((E.next t).z p hp _ h))

theorem full_all (s : Rot) (h : (E.C r).Full (xval r u) (yval r u) V₀) :
    (E.C s).Full (xval s u) (yval s u) V₀ := by
  refine rotate_all r s (fun t => (E.C t).Full (xval t u) (yval t u) V₀) (fun t e => ?_) h
  rw [(rot_next t u).1,(rot_next t u).2]
  exact unit_rotate (E.next t) e

theorem pair_ne (h : E.pair u r p q) : p ≠ q := by
  intro eq
  exact slot_ne true _ _ (h.2.2.1.symm.trans
    ((congrArg (E.C r).F.lab eq).trans h.2.2.2))

theorem contains (h : E.pair u r p q) (hz : z ∈ S) (a : E.active u r z) :
    z ∈ line p q := by
  rcases a with eq|eq|eq
  · rw [(E.C r).F.inj hz h.1 (eq.trans h.2.2.1.symm)]
    exact left_mem_line _ _
  · rw [(E.C r).F.inj hz h.2.1 (eq.trans h.2.2.2.symm)]
    exact right_mem_line _ _
  exact (E.C r).F.joins h.1 h.2.1 hz h.2.2.1 h.2.2.2
    (by rw [eq]; simp [hits,APGeo.diag])

theorem identify {s : Rot} {x y : Point} (h : E.pair u r p q) (g : E.pair u s x y) :
    line p q = line x y :=
  line_unique ⟨p,q,E.pair_ne u r h,rfl⟩
    (E.contains u r h g.1 (E.active_all u s r g.1 (.inl g.2.2.1)))
    (E.contains u r h g.2.1 (E.active_all u s r g.2.1 (.inr (.inl g.2.2.2))))
    (E.pair_ne u s g)

theorem line_exists : ∃ l : Set Point, ∀ r p q, E.pair u r p q → l = line p q := by
  by_cases h : ∃ r p q, E.pair u r p q
  · obtain ⟨t,x,y,e⟩ := h
    exact ⟨line x y,fun _ _ _ f => E.identify u t e f⟩
  exact ⟨∅,fun t x y e => (h ⟨t,x,y,e⟩).elim⟩

def carrier := (E.line_exists u).choose

theorem at_pair (h : E.pair u r p q) : E.carrier u = line p q :=
  (E.line_exists u).choose_spec r p q h

def blocked (V₀ : Finset (Set Point)) (A : Point → Point → Set Point) (v : View) (u : Pt) :=
  ∀ p q, E.pair u v.1 p q → line p q ∈ V₀ →
    if v.2 then A p q ≠ (E.C v.1).Q else A q p ≠ (E.C v.1).P

theorem block_test (h : E.pair u r p q) (A : Point → Point → Set Point)
    (V₀ : Finset (Set Point)) :
    (E.blocked V₀ A (r,true) u ↔ (line p q ∈ V₀ → A p q ≠ (E.C r).Q)) ∧
    (E.blocked V₀ A (r,false) u ↔ (line p q ∈ V₀ → A q p ≠ (E.C r).P)) := by
  have eq (x y : Point) (b : E.pair u r x y) : x = p ∧ y = q :=
    ⟨(E.C r).F.inj b.1 h.1 (b.2.2.1.trans h.2.2.1.symm),
      (E.C r).F.inj b.2.1 h.2.1 (b.2.2.2.trans h.2.2.2.symm)⟩
  constructor
  · refine ⟨fun f => f _ _ h,fun f x y e => ?_⟩
    obtain ⟨rfl,rfl⟩ := eq x y e
    exact f
  refine ⟨fun f => f _ _ h,fun f x y e => ?_⟩
  obtain ⟨rfl,rfl⟩ := eq x y e
  exact f

#print axioms active_all
#print axioms full_all
#print axioms pair_ne
#print axioms contains
#print axioms identify
#print axioms line_exists
#print axioms at_pair
#print axioms block_test
end Atlas
#print axioms calibrated_unit
#print axioms unit_rotate
#print axioms rot_next
#print axioms rotate_all
end
end OrchardAudit86.Anchor
