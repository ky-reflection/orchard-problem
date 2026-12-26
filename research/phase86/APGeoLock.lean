import research.phase86.APGeoRoom
import research.phase86.AnchorPlane

/-! Consecutive true grid columns have the same unordered pair of partner axes.
The two local witnesses can be chosen independently. -/
open Orchard Finset
namespace OrchardAudit86.APGeoRoom
open Anchor PoleStep
open scoped Classical
noncomputable section

/-- A one-sided observation of a neighboring column. The neighboring
partner is on the axis chosen *at this end*. There is no requirement
on the axis assignment made locally at the other column. -/
def FromEnd (A : Point → Point → Set Point) (p : Point) (x y : Dual)
    (L R : Finset Point) : Prop :=
  ∀ q ∈ L, ∃ r ∈ L, r ≠ q ∧ ∃ u ∈ R, ∃ v ∈ R, v ≠ u ∧
    Rooms x y q r u v ∧ IsLine (A p q) ∧ q ∈ A p q ∧ u ∈ A p q

/-- The two triangles at a base edge in the measured affine chart.
A common choice of signs of the two base forms tracks the same edge
on the projective line, including a possible wrapped gap. -/
def LocalRooms (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) : Prop :=
  ∀ p ∈ S, ∀ a b, Neighbors (columns S τ p) a b →
    a ∉ marks S V τ p → b ∉ marks S V τ p →
      ∃ x y : Dual, eval x p = 0 ∧ eval y p = 0 ∧
        FromEnd A p x y (partners S τ p a) (partners S τ p b) ∧
        FromEnd A p y x (partners S τ p b) (partners S τ p a)

theorem two_options {L : Finset Point} {q r t : Point}
    (h : L.card ≤ 2) (hq : q ∈ L) (hr : r ∈ L) (hne : r ≠ q) (ht : t ∈ L) :
    t = q ∨ t = r := by
  by_contra hh
  have hn : t ≠ q := fun e => hh (.inl e)
  have hm : t ≠ r := fun e => hh (.inr e)
  have hs : ({t,r,q} : Finset Point) ⊆ L := insert_subset ht (insert_subset hr (singleton_subset_iff.mpr hq))
  have hl := (card_le_card hs).trans h
  simp [hn,hm,hne] at hl

variable {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ}
  {A : Point → Point → Set Point} {p : Point}

theorem same_column (cut : Cut S τ) (hp : p ∈ S)
    {q r : Point} {a : ℝ} (hq : q ∈ partners S τ p a)
    (hr : r ∈ partners S τ p a) : r ∈ line p q := by
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  obtain ⟨hr,er⟩ := mem_filter.mp hr
  rw [(point_line cut hp hq hr).mp (eq.trans er.symm)]
  exact right_mem_line _ _

theorem common_axis (cut : Cut S τ) (valid : V ⊆ tripleLines S) (hp : p ∈ S)
    {a b : ℝ} (hab : Neighbors (columns S τ p) a b)
    (ha : a ∉ marks S V τ p) (hb : b ∉ marks S V τ p)
    {x y : Dual} (hxp : eval x p = 0)
    (left : FromEnd A p x y (partners S τ p a) (partners S τ p b))
    (right : FromEnd A p y x (partners S τ p b) (partners S τ p a))
    {q : Point} (hq : q ∈ partners S τ p a) :
    ∃ u ∈ partners S τ p b, A p q = A p u := by
  obtain ⟨r,hr,hrq,u,hu,v,hv,hvu,hroom,hl,hql,hul⟩ := left q hq
  obtain ⟨v',hv',hv'u,q',hq',r',hr',hr'q',hroom',hl',hul',hql'⟩ := right u hu
  have hL := two_partners cut valid hp hab.1 ha
  have hR := two_partners cut valid hp hab.2.1 hb
  have eqv := (two_options hR hu hv hvu hv').resolve_left hv'u
  subst v'
  have npq := (mem_erase.mp (mem_filter.mp hq).1).1.symm
  have npu := (mem_erase.mp (mem_filter.mp hu).1).1.symm
  rcases two_options hL hq hr hrq hq' with eq|eq
  · subst q'
    have ne : q ≠ u := by
      intro e
      subst u
      exact hab.2.2.1 ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hu).2)
    exact ⟨u, hu, (line_unique hl hql hul ne).trans (line_unique hl' hql' hul' ne).symm⟩
  · subst q'
    have eqr := (two_options hL hq hr hrq hr').resolve_right hr'q'
    subst r'
    exact (face_lock hxp npq npu (same_column cut hp hq hr)
      (same_column cut hp hu hv) hroom.1 hroom'.turn.flip.1).elim

theorem propagate (cut : Cut S τ) (valid : V ⊆ tripleLines S)
    (data : LocalRooms S V τ A) : Propagate S V τ A := by
  intro p hp a b hab ha hb
  obtain ⟨x,y,ex,ey,hl,hr⟩ := data p hp a b hab ha hb
  apply Subset.antisymm
  · intro l h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,e⟩ := common_axis cut valid hp hab ha hb ex hl hr hq
    exact mem_image.mpr ⟨u,hu,e.symm⟩
  · intro l h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,e⟩ := common_axis cut valid hp hab.symm hb ha ey hr hl hq
    exact mem_image.mpr ⟨u,hu,e.symm⟩

#print axioms two_options
#print axioms same_column
#print axioms common_axis
#print axioms propagate
end
end OrchardAudit86.APGeoRoom
