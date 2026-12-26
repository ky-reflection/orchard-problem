import research.phase86.Ribbon

noncomputable section
namespace OrchardAudit86.Sweep.Ribbon
open Finset
open scoped Classical
variable {A : Type} {T : Type*} {s : Lines A} (w : Ribbon s T)

def times (e : A × ℕ × ℕ) :=
  (range w.N).filter fun i => w.r.alive e.1 i ∧ w.key e.1 i = e
def lo (e : A × ℕ × ℕ) := if h : (w.times e).Nonempty then (w.times e).min' h else 0
def hi (e : A × ℕ × ℕ) := if h : (w.times e).Nonempty then (w.times e).max' h else 0
def cover : Cover (A × ℕ × ℕ) T :=
  ⟨w.pieces,fun e => e.2.2,w.lo,w.hi,fun e => w.r.atTime e.1 (w.lo e)⟩

theorem span {e} (he : e ∈ w.pieces) :
    e.1 ∈ s.labels ∧ w.lo e ∈ w.times e ∧ w.hi e ∈ w.times e := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have u : (w.times (w.key a i)).Nonempty :=
    ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩⟩
  refine ⟨ha,?_,?_⟩
  · rw [lo,dite_eq_left u]
    exact min'_mem _ _
  rw [Ribbon.hi,dite_eq_left u]
  exact max'_mem _ _

theorem include_key {a i} (ha : a ∈ s.labels) (hi : i < w.N) (u : w.r.alive a i) :
    w.key a i ∈ w.pieces ∧ w.cover.ticket (w.key a i) = w.r.atTime a i ∧
    w.lo (w.key a i) ≤ i ∧ i ≤ w.hi (w.key a i) := by
  have m : w.key a i ∈ w.pieces :=
    mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,u⟩,rfl⟩⟩
  have t : i ∈ w.times (w.key a i) := mem_filter.mpr ⟨mem_range.mpr hi,u,rfl⟩
  have ht : (w.times (w.key a i)).Nonempty := ⟨i,t⟩
  obtain ⟨_,p,e⟩ := mem_filter.mp (w.span m).2.1
  refine ⟨m,w.r.constancy a p u (w.near a (congrArg (fun z => z.2.1) e)).1,?_⟩
  rw [lo,dite_eq_left ht,Ribbon.hi,dite_eq_left ht]
  exact ⟨min'_le _ _ t,le_max' _ _ t⟩

theorem window {b t e} (he : e ∈ w.cover.active b t) :
    e.1 ∈ s.labels ∧ w.tag e.1 t = e.2.1 ∧ e.2.2 = b ∧
    b*w.B ≤ s.below e.1 (w.x t) + w.B ∧
    s.below e.1 (w.x t) < b*w.B + 2*w.B + 2 := by
  obtain ⟨m,hb,hl,hh⟩ := mem_filter.mp he
  change e.2.2 = b at hb
  obtain ⟨h,p,q⟩ := w.span m
  obtain ⟨_,u,e₁⟩ := mem_filter.mp p
  obtain ⟨_,_,e₂⟩ := mem_filter.mp q
  have a : w.tag e.1 (w.lo e) = e.2.1 := congrArg (fun z => z.2.1) e₁
  have d : w.tag e.1 (w.hi e) = e.2.1 := congrArg (fun z => z.2.1) e₂
  have y : w.band (w.lo e) = b := (congrArg (fun z => z.2.2) e₁).trans hb
  have htag := le_antisymm ((w.mono_tag e.1 hh).trans d.le)
    (a.ge.trans (w.mono_tag e.1 hl))
  have z := w.near e.1 (a.trans htag.symm)
  have loc := w.location u
  rw [y] at loc
  exact ⟨h,htag,hb,by omega⟩

theorem depth (b t) : (w.cover.active b t).card ≤ 6*w.B := by
  let f := fun e : A × ℕ × ℕ => s.below e.1 (w.x t) + w.B - b*w.B
  refine le_trans (card_le_card_of_injOn (t := range (6*w.B)) f ?_ ?_) (card_range _).le
  · intro e he
    have h := w.window he
    have := w.pos
    apply mem_range.mpr
    unfold f
    omega
  · intro e he e' he' eq
    obtain ⟨m,u,p,k,_⟩ := w.window he
    obtain ⟨m',u',p',k',_⟩ := w.window he'
    unfold f at eq
    have a := s.ordered (w.x t) m m' (by dsimp; omega)
    rw [a] at u
    exact Prod.ext a (Prod.ext (u.symm.trans u') (p.trans p'.symm))

end OrchardAudit86.Sweep.Ribbon
#print axioms OrchardAudit86.Sweep.Ribbon.include_key
#print axioms OrchardAudit86.Sweep.Ribbon.depth
