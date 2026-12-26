import research.phase86.AnchorRing

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Orchard.RealRows Orchard.Dual PoleStep Weave APGeo Hole
variable {S : Finset Point} {τ : ℝ} {V₀ : Finset (Set Point)}
    {A : Point → Point → Set Point} {p q r : Point}

namespace Gauge
variable (C : Gauge S) (G : Tiny S) (x y : ℝ)

theorem germ_of_unit {D : RingData S τ C.F x y}
    (hm : D.m = G.R 0) (hl : D.lower = G.R 1) (hu : D.upper = G.R (-1))
    {d : ℝ} (u : d=1 ∨ d= -1) (h : C.Standard G x y d) : D.hasOrbit := by
  have a := (h.2.2.2 0 (by decide)).2.2
  have b := (h.2.2.2 1 (by decide)).2.2
  have c := (h.2.2.2 (-1) (by decide)).2.2
  unfold RingData.hasOrbit
  rw [hm,hl,hu,a,b,c]
  rcases u with rfl|rfl <;> simp

theorem measured_ring (cut : Cut S τ) (sp : Spans S) (axes : HasAxes S V₀ A)
    (h : C.Both x y V₀) :
    ∃ D : RingData S τ C.F x y, line D.p D.q ∈ V₀ ∧
      A D.p D.q = C.Q ∧ A D.q D.p = C.P ∧ (D.hasOrbit ↔ C.Full x y V₀) := by
  by_cases he : C.Full x y V₀
  · obtain ⟨G,hg,d,hd,st⟩ := he
    have base := C.original_base G x y st
    obtain ⟨D,a,b,m,l,u⟩ := C.ring_exists G x y cut sp base
    have ax := axes G hg
    refine ⟨D,?_,?_,?_,iff_of_true (C.germ_of_unit G x y m l u hd st)
      ⟨G,hg,d,hd,st⟩⟩
    · rw [a,b]; exact hg
    · rw [a,b]; exact ax.2.1.trans base.2.1
    · rw [a,b]; exact ax.1.trans base.1
  obtain ⟨G,hg,base⟩ := h
  obtain ⟨D,a,b,m,l,_⟩ := C.ring_exists G x y cut sp base
  have ax := axes G hg
  refine ⟨D,?_,?_,?_,iff_of_false (fun germ => he ⟨G,hg,
    C.normalize_germ G x y base m l germ⟩) he⟩
  · rw [a,b]; exact hg
  · rw [a,b]; exact ax.2.1.trans base.2.1
  · rw [a,b]; exact ax.1.trans base.1

theorem second_unit (cut : Cut S τ) (sp : Spans S)
    {d : ℝ} (unit : d=1 ∨ d= -1) (st : C.Standard G x y d)
    {i : ℤ} (hi : Within 1 i) :
    UnitAt (X C.F.labels) (x+d*i) ∧ UnitAt (Y C.F.labels) (y+d*i) := by
  have o := reg0 G
  have ex := (C.original_base G x y st).2.2.1
  have ey := (C.original_base G x y st).2.2.2
  have m : Within 2 i := by omega
  have n (j : ℤ) (hj : j=i+1 ∨ j=i-1) :
      Neighbors (X C.F.labels) (x+d*i) (x+d*j) ∧
      Neighbors (Y C.F.labels) (y+d*i) (y+d*j) := by
    have k : Within 2 j := by omega
    have u := tiny_gap G cut sp m k hj
    have e := st.2.2.2 i m
    have a := st.2.2.2 j k
    exact ⟨original_order (F := C.F) (s := true) cut o.q_mem (v := y) ey
      (mem_erase.mpr ⟨G.pq m (Weave.zero _),tiny_P G m⟩)
      (mem_erase.mpr ⟨G.pq k (Weave.zero _),tiny_P G k⟩) e.1 a.1 u.1,
      original_order (F := C.F) (s := false) cut o.p_mem (v := x) ex
      (mem_erase.mpr ⟨(G.pq (Weave.zero _) m).symm,tiny_Q G m⟩)
      (mem_erase.mpr ⟨(G.pq (Weave.zero _) k).symm,tiny_Q G k⟩) e.2.1 a.2.1 u.2.1⟩
  have l := n (i-1) (.inr rfl)
  have r := n (i+1) (.inl rfl)
  rcases unit with rfl|rfl
  · push_cast at l r
    rw [show x+1*((i:ℝ)-1)=x+1*i-1 by ring,show y+1*((i:ℝ)-1)=y+1*i-1 by ring] at l
    rw [show x+1*((i:ℝ)+1)=x+1*i+1 by ring,show y+1*((i:ℝ)+1)=y+1*i+1 by ring] at r
    exact ⟨⟨l.1,r.1⟩,l.2,r.2⟩
  · push_cast at l r
    rw [show x+ -1*((i:ℝ)-1)=x+ -1*i+1 by ring,show y+ -1*((i:ℝ)-1)=y+ -1*i+1 by ring] at l
    rw [show x+ -1*((i:ℝ)+1)=x+ -1*i-1 by ring,show y+ -1*((i:ℝ)+1)=y+ -1*i-1 by ring] at r
    exact ⟨⟨r.1,l.1⟩,r.2,l.2⟩

theorem second_data (cut : Cut S τ) (sp : Spans S)
    (h : C.Full x y V₀) (a b : ℝ) (sum : a+b=x+y) (side : a=x+1 ∨ a=x-1) :
    UnitAt (X C.F.labels) a ∧ UnitAt (Y C.F.labels) b ∧
    ∃ p ∈ S, ∃ q ∈ S.erase p, ∃ u ∈ S.erase p,
      C.F.lab p = APGeo.diag (x+y) ∧
      C.F.lab q = vert x ∧ C.F.lab u = vert a ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p u) := by
  obtain ⟨G,_,d,unit,st⟩ := h
  have first (i : ℤ) (hi : i=0+1 ∨ i=0-1) (eq : x+d*i=a) :
      ∃ p ∈ S, ∃ q ∈ S.erase p, ∃ u ∈ S.erase p,
        C.F.lab p = APGeo.diag (x+y) ∧
        C.F.lab q = vert x ∧ C.F.lab u = vert a ∧
        Neighbors (columns S τ p) (slope τ p q) (slope τ p u) := by
    have m : Within 2 i := by omega
    have o := Weave.zero 2
    exact ⟨_,tiny_R G o,_,mem_erase.mpr ⟨(G.rp o o).symm,tiny_P G o⟩,
      _,mem_erase.mpr ⟨(G.rp o m).symm,tiny_P G m⟩,
      by simpa using (st.2.2.2 0 o).2.2,(C.original_base G x y st).2.2.1,
      by rw [← eq];exact (st.2.2.2 i m).1,(tiny_gap G cut sp o m hi).2.2⟩
  obtain ⟨i,hi,e⟩ : ∃ i : ℤ, (i=0+1 ∨ i=0-1) ∧ x+d*i=a := by
    rcases unit with rfl|rfl <;> rcases side with rfl|rfl
    · exact ⟨1,by decide,by norm_num⟩
    · exact ⟨-1,by decide,by norm_num; ring⟩
    · exact ⟨-1,by decide,by norm_num⟩
    · exact ⟨1,by decide,by norm_num; ring⟩
  have u := C.second_unit G x y cut sp unit st (i:=i) (by omega)
  have v := C.second_unit G x y cut sp unit st (i:= -i) (by omega)
  have by' : y + d * ((-i:ℤ):ℝ) = b := by push_cast; linarith
  rw [e] at u
  rw [by'] at v
  exact ⟨u.1,v.2,first i hi e⟩

#print axioms germ_of_unit
#print axioms measured_ring
#print axioms second_unit
#print axioms second_data
end Gauge
end
end OrchardAudit86.Anchor
