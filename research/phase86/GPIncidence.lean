import research.phase86.GPPhysical
import research.phase86.GPSTTickets
import research.phase86.GPBlocks

/-! From affine point-axis incidences to a weighted pole table.
    Every oriented edge injects into the original labels on its line.
    Two center tickets determine a true line. Both facts are proved here. -/
namespace OrchardAudit86.GP
open Finset Orchard
open scoped Classical
noncomputable section

theorem axis_unique {u v X Y : Point} (hne : u ≠ v)
    (hu : onAxis u X) (hv : onAxis v X) (hu' : onAxis u Y) (hv' : onAxis v Y) :
    X = Y := by
  unfold onAxis at *
  have h : u.1 ≠ v.1 := by
    intro ha
    apply hne
    rw [ha] at hu
    exact Prod.ext ha (by linarith)
  have hh : (u.1-v.1)*(X.1-Y.1) = 0 := by linear_combination hu - hv - hu' + hv'
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h))
  rw [e] at hu
  exact Prod.ext e (hu.symm.trans hu')

variable {A : Type} {C P T : Type*}
variable {s : Sweep.Lines A} {S : Finset C} {g : PoleTable C P T}
variable {center : C → Point} {code : T → A × Point} {pole : P → Point}

namespace Physical
variable (h : Physical s S g center code pole)
include h

theorem same_axis {a b : T × Bool} (ha : a ∈ g.oriented) (hb : b ∈ g.oriented)
    (he : g.edge a = g.edge b) : (code a.1).2 = (code b.1).2 := by
  obtain ⟨hne,h₁,h₂⟩ := h.polar a ha
  obtain ⟨_,h₃,h₄⟩ := h.polar b hb
  rw [← he] at h₃ h₄
  exact axis_unique hne h₁ h₂ h₃ h₄

theorem same_direction {a b : T × Bool} (ha : a ∈ g.oriented) (hb : b ∈ g.oriented)
    (he : g.edge a = g.edge b) (hl : (code a.1).1 = (code b.1).1) : a = b := by
  have e := h.code_inj (mem_product.mp ha).1 (mem_product.mp hb).1
    (Prod.ext hl (h.same_axis ha hb he))
  obtain ⟨u,d⟩ := a
  obtain ⟨v,d'⟩ := b
  change u = v at e
  subst v
  have flip := h.flip u (mem_product.mp ha).1
  have hn := (h.polar (u,d) ha).1
  cases d <;> cases d' <;> try rfl
  · rw [flip] at he
    exact False.elim (hn (congrArg pole (congrArg Prod.fst he)))
  · rw [flip] at he hn
    exact False.elim (hn (congrArg pole (congrArg Prod.fst he)))

theorem two_labels {x y : C} (hx : x ∈ S) (hy : y ∈ S)
    (he : g.a x = g.a y) (hf : g.b x = g.b y ∨ g.c x = g.c y) : x = y := by
  have impl (u v : T) (hu : Uses g x u) (hv : Uses g x v)
      (hu' : Uses g y u) (hv' : Uses g y v) (hne : (code u).1 ≠ (code v).1) : x = y := by
    have a := h.on_center x hx u hu
    have b := h.on_center x hx v hv
    have c := h.on_center y hy u hu'
    have d := h.on_center y hy v hv'
    have hd : (s.m (code u).1,s.b (code u).1) ≠ (s.m (code v).1,s.b (code v).1) := by
      intro hi
      exact hne (s.separate _ (mem_filter.mp a).1 _ (mem_filter.mp b).1
        (congrArg Prod.fst hi) (congrArg Prod.snd hi))
    exact h.center_inj hx hy (axis_unique hd (mem_filter.mp a).2 (mem_filter.mp b).2
      (mem_filter.mp c).2 (mem_filter.mp d).2)
  obtain ⟨hb,hc⟩ := h.distinct x hx
  rcases hf with he'|he'
  · exact impl _ _ (.inl rfl) (.inr (.inl rfl)) (.inl (congrArg Prod.fst he))
      (.inr (.inl (congrArg Prod.fst he'))) hb
  · exact impl _ _ (.inl rfl) (.inr (.inr rfl)) (.inl (congrArg Prod.fst he))
      (.inr (.inr (congrArg Prod.fst he'))) hc

theorem oriented_mem {x : C} (hx : x ∈ S) (a : T × Bool) (ha : Uses g x a.1) :
    a ∈ g.oriented := by
  apply mem_product.mpr
  exact ⟨h.present x hx _ ha,by cases a.2 <;> simp⟩

variable [DecidableEq P]

theorem edge_bound (i j : P) {u : T × Bool} (hu : u ∈ g.E i j) :
    ((g.E i j).card : ℝ) ≤ axisSize s code u.1 := by
  unfold axisSize
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (code z.1).1)
  · intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    have eq := h.same_axis ha (mem_filter.mp hu).1 (he.trans (mem_filter.mp hu).2.symm)
    rw [← eq]
    exact h.on_ticket _ (mem_product.mp ha).1
  · intro z hz w hw he
    exact h.same_direction (mem_filter.mp hz).1 (mem_filter.mp hw).1
      ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

theorem valid {V : Finset C} (hv : V ⊆ S) {L : ℝ}
    (hl : ∀ x ∈ V, shortest s g code x ≤ L) : g.Valid V L := by
  have a (x : C) (hx : x ∈ V) := h.oriented_mem (hv hx) (g.a x) (.inl rfl)
  have b (x : C) (hx : x ∈ V) := h.oriented_mem (hv hx) (g.b x) (.inr (.inl rfl))
  have c (x : C) (hx : x ∈ V) := h.oriented_mem (hv hx) (g.c x) (.inr (.inr rfl))
  refine ⟨h.endpoints,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have ha := h.endpoints _ (a x hx)
    have hb := h.endpoints _ (b x hx)
    rw [(h.triangle x (hv hx)).1] at ha
    rw [(h.triangle x (hv hx)).2.1] at hb
    exact mem_product.mpr ⟨(mem_product.mp ha).1,hb⟩
  · exact fun x hx => mem_filter.mpr ⟨a x hx,(h.triangle x (hv hx)).1⟩
  · exact fun x hx => mem_filter.mpr ⟨b x hx,(h.triangle x (hv hx)).2.1⟩
  · exact fun x hx => mem_filter.mpr ⟨c x hx,(h.triangle x (hv hx)).2.2⟩
  · intro x hx
    exact (h.edge_bound _ _ (u := g.a x)
      (mem_filter.mpr ⟨a x hx,(h.triangle x (hv hx)).1⟩)).trans (hl x hx)
  · exact fun _ hx _ hy => h.two_labels (hv hx) (hv hy)

end Physical

#print axioms axis_unique
#print axioms Physical.same_axis
#print axioms Physical.same_direction
#print axioms Physical.two_labels
#print axioms Physical.oriented_mem
#print axioms Physical.edge_bound
#print axioms Physical.valid
end
end OrchardAudit86.GP
