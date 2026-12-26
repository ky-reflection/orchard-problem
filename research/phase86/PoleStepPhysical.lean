import research.phase86.PoleStepTicket
/-! Constructing the GP physical table from local affine incidence data.
No agreement of orientations or of pole pairs across centers is assumed. -/
open Finset Orchard
namespace OrchardAudit86.GP.Local
open scoped Classical
noncomputable section
variable {A : Type} {C : Type*}

structure Config (s : Sweep.Lines A) (S : Finset C) (center : C → Point) where
  u : C → A × Point
  v : C → A × Point
  w : C → A × Point
  P : C → Point
  Q : C → Point
  R : C → Point
  inject : Set.InjOn s.m ↑s.labels
  unique : Set.InjOn center ↑S
  triple : ∀ x ∈ S, s.hits (center x).1 (center x).2 = {(u x).1,(v x).1,(w x).1}
  three : ∀ x ∈ S, (u x).1 ≠ (v x).1 ∧ (u x).1 ≠ (w x).1 ∧ (v x).1 ≠ (w x).1
  local_u : ∀ x ∈ S, Mark s (u x) (P x) (Q x)
  local_v : ∀ x ∈ S, Mark s (v x) (Q x) (R x)
  local_w : ∀ x ∈ S, Mark s (w x) (R x) (P x)
  small_v : ∀ x ∈ S, axisSize s id (u x) ≤ axisSize s id (v x)
  small_w : ∀ x ∈ S, axisSize s id (u x) ≤ axisSize s id (w x)

variable {s : Sweep.Lines A} {S : Finset C} {center : C → Point}

def chosen (s : Sweep.Lines A) (u : A × Point) : Point × Point :=
  if h : ∃ e : Point × Point, Mark s u e.1 e.2 then h.choose else ((0,0),(0,0))

def edge (s : Sweep.Lines A) (t : (A × Point) × Bool) : Point × Point :=
  if t.2 then (chosen s t.1).swap else chosen s t.1

def direct (s : Sweep.Lines A) (u : A × Point) (P Q : Point) : (A × Point) × Bool :=
  (u,decide (chosen s u ≠ (P,Q)))

theorem chosen_spec {u : A × Point} {P Q : Point} (h : Mark s u P Q) :
    Mark s u (chosen s u).1 (chosen s u).2 := by
  have he : ∃ e : Point × Point, Mark s u e.1 e.2 := ⟨(P,Q),h⟩
  rw [chosen,dite_eq_left he]
  exact he.choose_spec

theorem edge_direct {u : A × Point} {P Q : Point} (h : Mark s u P Q)
    (hinj : Set.InjOn s.m ↑s.labels) : edge s (direct s u P Q) = (P,Q) := by
  have he := (chosen_spec h).unique h hinj
  by_cases e : chosen s u = (P,Q)
  · simp [edge,direct,e]
  · have h' := he.resolve_left (fun g => e (Prod.ext g.1 g.2))
    simpa [edge,direct,e] using (show (chosen s u).swap = (P,Q) from Prod.ext h'.2 h'.1)

namespace Config
variable (D : Config s S center)

def tickets := S.biUnion fun x => {D.u x,D.v x,D.w x}

def table : PoleTable C Point (A × Point) where
  poles := D.tickets.image (fun t => (chosen s t).1) ∪
    D.tickets.image (fun t => (chosen s t).2)
  tickets := D.tickets
  edge := edge s
  tri := fun x => (D.P x,D.Q x,D.R x)
  a := fun x => direct s (D.u x) (D.P x) (D.Q x)
  b := fun x => direct s (D.v x) (D.Q x) (D.R x)
  c := fun x => direct s (D.w x) (D.R x) (D.P x)

theorem uses {x : C} {t : A × Point} :
    Uses D.table x t ↔ t = D.u x ∨ t = D.v x ∨ t = D.w x := Iff.rfl

theorem ticket_mark {t : A × Point} (ht : t ∈ D.table.tickets) :
    Mark s t (chosen s t).1 (chosen s t).2 := by
  obtain ⟨x,hx,ht⟩ := mem_biUnion.mp ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact chosen_spec (D.local_u _ hx)
  · exact chosen_spec (D.local_v _ hx)
  · exact chosen_spec (D.local_w _ hx)

theorem endpoints {t : (A × Point) × Bool} (ht : t ∈ D.table.oriented) :
    D.table.edge t ∈ D.table.poles ×ˢ D.table.poles := by
  have hu := (mem_product.mp ht).1
  have e₁ : (chosen s t.1).1 ∈ D.table.poles :=
    mem_union.mpr (.inl (mem_image_of_mem (fun z => (chosen s z).1) hu))
  have e₂ : (chosen s t.1).2 ∈ D.table.poles :=
    mem_union.mpr (.inr (mem_image_of_mem (fun z => (chosen s z).2) hu))
  change edge s t ∈ _
  rw [edge]
  split
  · exact mem_product.mpr ⟨e₂,e₁⟩
  · exact mem_product.mpr ⟨e₁,e₂⟩

theorem polar {t : (A × Point) × Bool} (ht : t ∈ D.table.oriented) :
    (edge s t).1 ≠ (edge s t).2 ∧ onAxis (edge s t).1 t.1.2 ∧ onAxis (edge s t).2 t.1.2 := by
  obtain ⟨_,hn,hx,hy⟩ := (D.ticket_mark (mem_product.mp ht).1).data
  rw [edge]
  split
  · exact ⟨hn.symm,hy,hx⟩
  · exact ⟨hn,hx,hy⟩

theorem physical : Physical s S D.table center id id where
  center_inj := D.unique
  hits := by
    intro x hx
    obtain ⟨a,b,c⟩ := D.three x hx
    rw [D.triple x hx]
    simp [a,b,c]
  on_center := by
    intro x hx t hu
    rw [D.triple x hx]
    rcases D.uses.mp hu with rfl|rfl|rfl <;> simp
  unique_label := by
    intro x hx u v hu hv h
    obtain ⟨a,b,c⟩ := D.three x hx
    change u.1 = v.1 at h
    rcases D.uses.mp hu with rfl|rfl|rfl <;>
      rcases D.uses.mp hv with rfl|rfl|rfl <;> first | rfl | contradiction | exact (a h.symm).elim | exact (b h.symm).elim | exact (c h.symm).elim
  code_inj := fun _ _ _ _ h => h
  on_ticket := fun t ht => (D.ticket_mark ht).data.1
  present := by
    intro x hx t hu
    exact mem_biUnion.mpr ⟨x,hx,by simpa only [mem_insert,mem_singleton] using D.uses.mp hu⟩
  smallest := by
    intro x hx t hu
    rcases D.uses.mp hu with rfl|rfl|rfl
    · exact le_rfl
    · exact D.small_v x hx
    · exact D.small_w x hx
  distinct := fun x hx => ⟨(D.three x hx).1,(D.three x hx).2.1⟩
  endpoints := fun _ h => D.endpoints h
  polar := fun _ h => D.polar h
  flip := fun _ _ => rfl
  triangle := fun x hx => ⟨edge_direct (D.local_u x hx) D.inject,
    edge_direct (D.local_v x hx) D.inject,edge_direct (D.local_w x hx) D.inject⟩

end Config
#print axioms chosen_spec
#print axioms edge_direct
#print axioms Config.uses
#print axioms Config.ticket_mark
#print axioms Config.endpoints
#print axioms Config.polar
#print axioms Config.physical
end
end OrchardAudit86.GP.Local
