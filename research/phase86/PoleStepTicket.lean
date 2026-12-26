import research.phase86.PoleStepAffine
/-! The physical column-order model supplies the complete axial order test.
Each pole edge has local witnesses, not a preassigned globally consistent
orientation. -/
open Orchard Finset
namespace OrchardAudit86.GP.Local
open PoleStep
open scoped Classical
noncomputable section

variable {A : Type} {s : Sweep.Lines A}

def point (s : Sweep.Lines A) (i : A) : Point := (s.m i,s.b i)
def atX (X : Point) (t : ℝ) : Point := (t, X.2-t*X.1)
def time (s : Sweep.Lines A) (p i : A) := (s.b p - s.b i)/(s.m i - s.m p)
def times (s : Sweep.Lines A) (p : A) := (s.labels.erase p).image (time s p)
def axisValues (s : Sweep.Lines A) (X : Point) := (s.hits X.1 X.2).image s.m

theorem atX_on (X : Point) (t : ℝ) : onAxis (atX X t) X := by
  simp [onAxis,atX]

theorem axis_inj {X p q : Point} (hp : onAxis p X) (hq : onAxis q X) (h : p.1 = q.1) :
    p = q := by
  unfold onAxis at hp hq
  rw [h] at hp
  exact Prod.ext h (by linarith)

def timeMap {X : Point} {p : A} (off : ¬onAxis (point s p) X) : M where
  a := X.1
  b := s.b p-X.2
  c := 1
  d := -s.m p
  det := by
    intro h
    apply off
    unfold onAxis point
    dsimp
    linarith

theorem time_maps (inj : Set.InjOn s.m ↑s.labels)
    {X : Point} {p : A} (hp : p ∈ s.labels) (off : ¬onAxis (point s p) X)
    {i : A} (hi : i ∈ s.hits X.1 X.2) :
    Maps (timeMap off) (s.m i) (time s p i) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hi
  have ne : s.m i - s.m p ≠ 0 := by
    intro e
    have h := inj hm hp (sub_eq_zero.mp e)
    subst i
    exact off he
  simp only [Maps,timeMap,time,one_mul,← sub_eq_add_neg,div_mul_cancel₀ _ ne]
  unfold Sweep.Lines.y at he
  linear_combination he

theorem full_projection (inj : Set.InjOn s.m ↑s.labels)
    {X : Point} {p : A} (hp : p ∈ s.labels) (off : ¬onAxis (point s p) X) :
    Covers (timeMap off) (axisValues s X) (times s p) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hne : i ≠ p := by
    intro he
    subst i
    exact off (mem_filter.mp hi).2
  exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨hne,(mem_filter.mp hi).1⟩),
    time_maps inj hp off hi⟩

/-- Original times of the five axial labels, read by one off-axis witness. -/
structure Quintet (s : Sweep.Lines A) (u : A × Point) where
  p : A
  hp : p ∈ s.labels
  off : ¬onAxis (point s p) u.2
  l₂ : A
  l : A
  r : A
  r₂ : A
  m₁ : l₂ ∈ s.hits u.2.1 u.2.2
  m₂ : l ∈ s.hits u.2.1 u.2.2
  m₃ : u.1 ∈ s.hits u.2.1 u.2.2
  m₄ : r ∈ s.hits u.2.1 u.2.2
  m₅ : r₂ ∈ s.hits u.2.1 u.2.2
  e₁ : Neighbors (times s p) (time s p l₂) (time s p l)
  e₂ : Neighbors (times s p) (time s p l) (time s p u.1)
  e₃ : Neighbors (times s p) (time s p u.1) (time s p r)
  e₄ : Neighbors (times s p) (time s p r) (time s p r₂)
  n₁ : time s p l₂ ≠ time s p u.1
  n₂ : time s p l ≠ time s p r
  n₃ : time s p r₂ ≠ time s p u.1

def Quintet.window {u : A × Point} (w : Quintet s u) (inj : Set.InjOn s.m ↑s.labels) :
    Window (axisValues s u.2) (s.m u.1) :=
  (ProjectedWindow.mk (X := axisValues s u.2) (p := s.m u.1)
    (times s w.p) (timeMap w.off) (full_projection inj w.hp w.off)
    (s.m w.l₂) (s.m w.l) (s.m w.r) (s.m w.r₂) (time s w.p u.1)
    ⟨_,_,_,_,w.e₁,w.e₂,w.e₃,w.e₄,w.n₁,w.n₂,w.n₃⟩
    (mem_image_of_mem _ w.m₁) (mem_image_of_mem _ w.m₂) (mem_image_of_mem _ w.m₃)
    (mem_image_of_mem _ w.m₄) (mem_image_of_mem _ w.m₅)
    (time_maps inj w.hp w.off w.m₁) (time_maps inj w.hp w.off w.m₂)
    (time_maps inj w.hp w.off w.m₃) (time_maps inj w.hp w.off w.m₄)
    (time_maps inj w.hp w.off w.m₅)).axis

/-- Raw two-perspectivity incidence from a local sum-zero patch. -/
def route {X Y Z P Q : Point} (s : Sweep.Lines A) (k : Pair X Y Z P Q)
    (x y : ℝ) : Prop :=
  ∃ w ∈ s.labels, onAxis (point s w) Z ∧ ¬onAxis (point s w) X ∧
    point s w ∈ line (atX X x) k.C ∧ point s w ∈ line (atX X y) k.D

theorem route_via {X Y Z P Q : Point} {k : Pair X Y Z P Q}
    {x y : ℝ} (h : route s k x y) : k.proj.via x y := by
  obtain ⟨w,_,hz,hx,h₁,h₂⟩ := h
  exact ⟨send X (point s w),(axis_change hx Z).mpr hz,
    collinear_change (atX_on X x) k.cx hx h₁,
    collinear_change (atX_on X y) k.dx hx h₂⟩

/-- A local witness of the two physical poles of a ticket. -/
def Mark (s : Sweep.Lines A) (u : A × Point) (P Q : Point) : Prop :=
  P ≠ Q ∧ ∃ (Y Z : Point) (k : Pair u.2 Y Z P Q) (w : Quintet s u),
    (∃ i ∈ s.labels, k.C = point s i) ∧ (∃ i ∈ s.labels, k.D = point s i) ∧
    route s k (s.m w.l₂) (s.m w.l) ∧ route s k (s.m w.l) (s.m u.1) ∧
    route s k (s.m u.1) (s.m w.r) ∧ route s k (s.m w.r) (s.m w.r₂)

variable {u : A × Point} {P Q R T : Point}
theorem Mark.data (h : Mark s u P Q) :
    u.1 ∈ s.hits u.2.1 u.2.2 ∧ P ≠ Q ∧ onAxis P u.2 ∧ onAxis Q u.2 := by
  obtain ⟨hne,_,_,k,w,_⟩ := h
  exact ⟨w.m₃,hne,k.px,k.qx⟩

theorem Mark.unique (h : Mark s u P Q) (h' : Mark s u R T)
    (inj : Set.InjOn s.m ↑s.labels) :
    (P = R ∧ Q = T) ∨ (P = T ∧ Q = R) := by
  obtain ⟨_,_,_,k,w,_,_,a,b,c,d⟩ := h
  obtain ⟨_,_,_,k',w',_,_,a',b',c',d'⟩ := h'
  have e : k.proj.Observed (w.window inj) :=
    ⟨route_via a,route_via b,route_via c,route_via d⟩
  have e' : k'.proj.Observed (w'.window inj) :=
    ⟨route_via a',route_via b',route_via c',route_via d'⟩
  have j := k.proj.same_pair k'.proj e e'
  rw [k.proj_first,k.proj_second,k'.proj_first,k'.proj_second] at j
  simp only [Option.some.injEq] at j
  rcases j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact .inl ⟨axis_inj k.px k'.px h₁,axis_inj k.qx k'.qx h₂⟩
  · exact .inr ⟨axis_inj k.px k'.qx h₁,axis_inj k.qx k'.px h₂⟩

#print axioms atX_on
#print axioms axis_inj
#print axioms timeMap
#print axioms time_maps
#print axioms full_projection
#print axioms Quintet.window
#print axioms route_via
#print axioms Mark.data
#print axioms Mark.unique
end
end OrchardAudit86.GP.Local
