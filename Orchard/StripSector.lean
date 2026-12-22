import Orchard.StripSigns

/-!
# A corner collision forces a known point

When the two-step entry is the second preceding column, the
additional point on the joining line has to lie between the
corresponding rays from the old pivot. The two traced triangles
allow only the middle ray there.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual.Agree
open RealRows (Regular)

variable {S : Finset Point} {p q t a f r w c : Point}

private theorem parity {a b c d : Prop} (h : ((a ↔ b) ↔ ((a ↔ c) ↔ d))) :
    d ↔ (b ↔ c) := by tauto

theorem between (h : Regular S p q r) (hw : Regular S c w r)
    (h₁ : IsBase S p q t) (h₂ : IsBase S q c t)
    (ht : t ∉ line p q) (hc : c ∉ line p q) (ht' : t ∉ line p c)
    (hw₁ : w ∉ line p q) (hw₂ : w ∉ line p c) (hw₃ : w ∉ line q t)
    (hw₄ : w ∉ line q c) (hr₁ : r ∉ line q t) (hr₂ : r ∉ line q c)
    (hc' : c ∉ line q t) :
    ¬ (Agree (cross p q) w t ↔ Agree (cross p c) w t) := by
  have he : line p q = line p r := line_unique h.isLine (left_mem_line _ _) h.col h.pr
  have ht₀ : t ∉ line p r := he ▸ ht
  have hc₀ : c ∉ line p r := he ▸ hc
  have hw₅ := hw.q_mem
  have hm := hw.p_mem
  have hrt := skew ht₀
  have hrc := skew hc₀
  obtain ⟨A,h₁⟩ := h₁
  have hA := (corner h₁.tri h₁.first h₁.second h₁.pq hw₅ hm hw₁ hc).trans
    (corner h₁.tri h₁.second h₁.third h₁.qr hw₅ hm hw₃ hc').symm
  have hB := (corner h₁.tri h₁.first h₁.third h₁.pr hm h.r_mem (skew ht') hrt).trans
    (corner h₁.tri h₁.second h₁.third h₁.qr hm h.r_mem hc' hr₁).symm
  have hC := (edge h₂ hw₅ h.r_mem hw₄ hr₂ hw₃ hr₁).symm.trans
    (along hw (cross_zero.mpr (right_mem_line _ _)) (cross_zero.mpr (right_mem_line _ _))
      (mt cross_zero.mp hw₄) (mt cross_zero.mp hw₂) (mt cross_zero.mp hrc))
  intro hh
  apply cycle ht₀ ht' hc₀
  rw [← on_line h hc ht,hB]
  rw [chain _ w c t,chain (cross p c) w r t,hA,← hC,chain (cross q t) w c r] at hh
  exact parity hh

private theorem off (h : Regular S p q r) (ha : a ∉ line p q) : a ∉ line p r := by
  rwa [← line_unique h.isLine (left_mem_line _ _) h.col h.pr]

theorem crossed (h : Regular S p q r) (ha : Regular S p a f) (hw : Regular S c w r)
    (h₁ : IsBase S p q t) (h₂ : IsBase S q c t)
    (h₃ : IsBase S p a r) (h₄ : IsBase S p c f)
    (ht : t ∈ S) (ht₀ : t ∉ line p q) (ht₁ : t ∉ line p a)
    (ht₂ : t ∉ line p c) (hc : c ∉ line p q)
    (hw₁ : w ∉ line p q) (hw₂ : w ∉ line p c) (hw₃ : w ∉ line q t)
    (hw₄ : w ∉ line q c) (hr₁ : r ∉ line q t) (hr₂ : r ∉ line q c)
    (hc' : c ∉ line q t) : w ∈ line p a := by
  by_contra hn
  apply between h hw h₁ h₂ ht₀ hc ht₂ hw₁ hw₂ hw₃ hw₄ hr₁ hr₂ hc'
  exact (on_line h hw₁ ht₀).trans
    ((edge h₃ hw.q_mem ht hn ht₁ (off h hw₁) (off h ht₀)).symm.trans
      ((on_line ha hn ht₁).trans
        (edge h₄ hw.q_mem ht hw₂ ht₂ (off ha hn) (off ha ht₁)).symm))

end Orchard.Dual.Agree

#print axioms Orchard.Dual.Agree.between
#print axioms Orchard.Dual.Agree.crossed
