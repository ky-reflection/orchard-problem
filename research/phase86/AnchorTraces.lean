import research.phase86.AnchorDepth
import research.phase86.PoleStepWeave

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep

variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r u v : Point}

/-- At p, the partner q has two observed continuations. The common third
label r distinguishes its two possible triangular bases. -/
def Continuation (S : Finset Point) (τ : ℝ) (p q r u v : Point) (L : Set Point) :=
  Regular S p u v ∧ IsBase S p r u ∧ IsBase S p q v ∧
  Neighbors (columns S τ p) (slope τ p q) (slope τ p u) ∧ u ∈ L

def TwoSides (S : Finset Point) (τ : ℝ) (p q r : Point) (L : Set Point) :=
  IsLine L ∧ q ∈ L ∧
  ∃ a b c d, Continuation S τ p q r a b L ∧ Continuation S τ p q r c d L ∧
    a ≠ c ∧ slope τ p a ≠ slope τ p c

def Traced (S : Finset Point) (V₀ : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) :=
  ∀ p q r, Regular S p q r → line p q ∈ V₀ → TwoSides S τ p q r (A p q)

theorem as_regular (good : V₀ ⊆ tripleLines S) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (mem : line p q ∈ V₀) : ∃ r, Regular S p q r :=
  Regular.third hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm (mem_tripleLines.mp (good mem)).2

theorem traced_through (good : V₀ ⊆ tripleLines S) (data : Traced S V₀ τ A) :
    Through S V₀ A := by
  intro p hp q hq mem
  obtain ⟨r,h⟩ := as_regular good hp hq mem
  have h' := data p q r h mem
  exact ⟨h'.2.1,h'.1⟩

theorem along_base (sp : Spans S) (data : Traced S V₀ τ A)
    {L : Set Point} (h : Continuation S τ p q r u v L) (lq : q ∈ L)
    (hl : IsLine L) (mem : line p u ∈ V₀) : A p u = L := by
  obtain ⟨reg,_,hface,adj,mu⟩ := h
  have ne : q ≠ u := fun e => adj.2.2.1 (congrArg _ e)
  obtain ⟨new,nu,a,b,c,d,ha,hc,diff,_⟩ := data p u v reg mem
  have base : IsBase S p v q := by
    obtain ⟨f,hf⟩ := hface
    exact ⟨f,hf.swap⟩
  have nq : q ∈ A p u := by
    rcases IsBase.pair sp reg.swap_last ha.2.1 hc.2.1 diff base with e|e
    · rw [e]; exact ha.2.2.2.2
    · rw [e]; exact hc.2.2.2.2
  exact (line_unique new nq nu ne).trans (line_unique hl lq mu ne).symm

theorem traced_step (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (data : Traced S V₀ τ A) (hp : p ∈ S)
    {x y : ℝ} (adj : Neighbors (columns S τ p) x y)
    (mx : x ∉ marks S V₀ τ p) (my : y ∉ marks S V₀ τ p) :
    observed S τ A p x ⊆ observed S τ A p y := by
  intro L m
  obtain ⟨q,mq,rfl⟩ := mem_image.mp m
  obtain ⟨hq,eq⟩ := mem_filter.mp mq
  subst x
  have mem : line p q ∈ V₀ := by
    by_contra e
    exact mx (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩,rfl⟩)
  obtain ⟨r,h⟩ := as_regular good hp hq mem
  obtain ⟨hl,lq,a,b,c,d,ha,hc,_,ne⟩ := data p q r h mem
  have reach (s t : Point) (f : Continuation S τ p q r s t (A p q))
      (eq' : y = slope τ p s) : A p q ∈ observed S τ A p y := by
    have ms := mem_erase.mpr ⟨f.1.pq.symm,f.1.q_mem⟩
    have vv : line p s ∈ V₀ := by
      by_contra e
      exact my (mem_image.mpr ⟨s,mem_filter.mpr ⟨ms,e⟩,eq'.symm⟩)
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨ms,eq'.symm⟩,along_base sp data f lq hl vv⟩
  exact (third_neighbor ha.2.2.2.1 hc.2.2.2.1 ne adj).elim (reach a b ha) (reach c d hc)

theorem traced_propagate (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (data : Traced S V₀ τ A) : Propagate S V₀ τ A :=
  fun _ hp _ _ adj mx my => Subset.antisymm
    (traced_step sp good data hp adj mx my) (traced_step sp good data hp adj.symm my mx)


theorem traced_coherent (sp : Spans S) (good : V₀ ⊆ tripleLines S)
    (data : Traced S V₀ τ A) : Coherent S V₀ A := by
  intro p hp r hr q hq ne hv he
  by_cases eq : p = r
  · rw [eq]
  have h : Regular S p q r := ⟨hp,(mem_erase.mp hq).2,hr,(mem_erase.mp hq).1.symm,
    eq,ne,(show r ∈ line p q by rw [he]; exact left_mem_line _ _),
    (mem_tripleLines.mp (good hv)).2⟩
  obtain ⟨hl,mq,u,v,_,_,hu,_⟩ := data p q r h hv
  obtain ⟨hl',mq',x,y,z,w,hx,hz,diff,_⟩ := data r q p h.swap_last.swap.swap_last (he ▸ hv)
  have mu' : u ∈ A r q := by
    rcases IsBase.pair sp h.swap_last.swap hx.2.1 hz.2.1 diff hu.2.1.swap with h|h
    · rw [h]; exact hx.2.2.2.2
    · rw [h]; exact hz.2.2.2.2
  have qu : q ≠ u := fun e => hu.2.2.2.1.2.2.1 (congrArg _ e)
  exact (line_unique hl mq hu.2.2.2.2 qu).trans (line_unique hl' mq' mu' qu).symm

#print axioms traced_coherent
#print axioms as_regular
#print axioms traced_through
#print axioms along_base
#print axioms traced_step
#print axioms traced_propagate

end
end OrchardAudit86.Anchor
