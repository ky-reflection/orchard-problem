import Orchard.StripGrid

/-!
# The strip hexagon

The six surrounding triples are the rows and columns of a grid.
Its middle triple and the distinctness of three labels on one family
suffice to rule out all accidental coincidences of grid points.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows
open OrchardPlane (Form)

variable {S : Finset Point} {a b c d e : Point}

theorem Regular.diff (h : Regular S a b c) (h' : Regular S a d e) (hd : b ≠ d) : c ≠ e := by
  intro he
  subst e
  exact hd (h.swap_last.unique h'.swap_last)

theorem Regular.first_diff (h : Regular S a b c) (h' : Regular S d e c) (hd : b ≠ e) :
    a ≠ d := by
  intro he
  subst d
  exact hd (h.swap_last.unique h'.swap_last)

private theorem Regular.separate (h : Regular S a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨h.pq,h.pr,h.qr⟩

def ZeroAt (F : Form ℝ) (x : Point) : Prop := F.value x.1 x.2 = 0

structure Hexagon (S : Finset Point) (p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : Point) : Prop where
  dn : q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₁ ≠ q₂
  center : Regular S p₁ q₁ r₁
  row₁ : Regular S p₀ q₀ r₁
  row₂ : Regular S p₁ q₂ r₂
  row₃ : Regular S p₂ q₁ r₀
  col₁ : Regular S p₀ q₁ r₂
  col₂ : Regular S p₁ q₀ r₀
  col₃ : Regular S p₂ q₂ r₁

namespace Hexagon

variable {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : Point}
  {F : Form ℝ} (h : Hexagon S p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂)
include h

theorem nodup : [p₀,q₀,r₁,r₂,p₁,q₂,q₁,r₀,p₂].Nodup := by
  obtain ⟨hn,c,a,b,f,u,v,w⟩ := h
  obtain ⟨h₀,h₁,h₂⟩ := hn
  have := a.first_diff c h₀
  have := a.first_diff w h₁
  have := c.first_diff w h₂
  have := v.diff c h₀
  have := v.diff b h₁
  have := c.diff b h₂
  have := u.first_diff b.swap c.pq.symm
  have := f.first_diff v.swap c.pq.symm
  have := a.swap_last.first_diff v.swap_last.swap c.pr.symm
  have := w.swap_last.first_diff b.swap_last.swap c.pr.symm
  have := a.swap_last.diff u c.qr.symm
  have := w.swap_last.diff f c.qr.symm
  have := a.separate
  have := b.separate
  have := c.separate
  have := f.separate
  have := u.separate
  have := v.separate
  have := w.separate
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  grind

private theorem fill {x : Point} (hx : x ∈ [p₀,q₀,r₁,r₂,p₁,q₂,q₁,r₀,p₂])
    (hz : ∀ t ∈ [p₀,q₀,r₁,r₂,p₁,q₂,q₁,r₀,p₂], t ≠ x → ZeroAt F t) : ZeroAt F x :=
  Regular.grid h.row₁ h.row₂.swap_last.swap h.row₃.swap.swap_last
    h.col₁.swap_last h.col₂.swap h.col₃.swap_last.swap.swap_last h.nodup hx hz

theorem add_p (hp₀ : ZeroAt F p₀) (hp₁ : ZeroAt F p₁)
    (hq₀ : ZeroAt F q₀) (hq₁ : ZeroAt F q₁) (hq₂ : ZeroAt F q₂)
    (hr₀ : ZeroAt F r₀) (hr₁ : ZeroAt F r₁) (hr₂ : ZeroAt F r₂) :
    ZeroAt F p₂ := by
  apply h.fill (by simp)
  intro t ht ht'
  simp only [List.mem_cons,List.not_mem_nil] at ht
  grind

theorem add_q (hp₀ : ZeroAt F p₀) (hp₁ : ZeroAt F p₁) (hp₂ : ZeroAt F p₂)
    (hq₀ : ZeroAt F q₀) (hq₁ : ZeroAt F q₁)
    (hr₀ : ZeroAt F r₀) (hr₁ : ZeroAt F r₁) (hr₂ : ZeroAt F r₂) :
    ZeroAt F q₂ := by
  apply h.fill (by simp)
  intro t ht ht'
  simp only [List.mem_cons,List.not_mem_nil] at ht
  grind

theorem add_r (hp₀ : ZeroAt F p₀) (hp₁ : ZeroAt F p₁) (hp₂ : ZeroAt F p₂)
    (hq₀ : ZeroAt F q₀) (hq₁ : ZeroAt F q₁) (hq₂ : ZeroAt F q₂)
    (hr₀ : ZeroAt F r₀) (hr₁ : ZeroAt F r₁) :
    ZeroAt F r₂ := by
  apply h.fill (by simp)
  intro t ht ht'
  simp only [List.mem_cons,List.not_mem_nil] at ht
  grind

end Hexagon
end Orchard.RealRows

#print axioms Orchard.RealRows.Hexagon.nodup
#print axioms Orchard.RealRows.Hexagon.add_p
#print axioms Orchard.RealRows.Hexagon.add_q
#print axioms Orchard.RealRows.Hexagon.add_r
