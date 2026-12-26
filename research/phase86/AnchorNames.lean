import research.phase86.AnchorKey
import research.phase86.APGeoSystem

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop} {r : Rot}

abbrev Charts (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (T : Finset Pt) (center : Pt → Set Point)
    (blocked : View → Pt → Prop) :=
  ∀ r, RealChart S V τ A T center blocked r

variable (C : Charts S V τ A T center blocked)

def signature : Name :=
  {z | ∃ r s, z = ((C r).axis (!s),((C r).F.track (!s)).orbit)}

def PairAt (u : Pt) (v : View) (p q : Point) : Prop :=
  (C v.1).F.lab p = slot v.2 (anchor v u) ∧
  (C v.1).F.lab q = slot (!v.2) (indexAt v u)

def CoversPairs : Prop :=
  ∀ u ∈ T, ∀ p ∈ S, ∀ q ∈ S.erase p, line p q = center u →
    ∃ v : View, PairAt C u v p q

theorem pair_track (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {u : Pt} (h : u ∈ T) {p q : Point} (hp : p ∈ S) (hq : q ∈ S.erase p)
    {v : View} (pair : PairAt C u v p q) :
    A p q = (C v.1).axis (!v.2) ∧
    LocalTrack S τ p q (A p q) ((C v.1).F.track (!v.2)) (indexAt v u) := by
  rcases v with ⟨r,s⟩
  obtain ⟨p',hp',q',hq',ep,eq,_,ea,⟨f⟩⟩ := (C r).locate h s
  have h1 : p' = p := (C r).F.inj hp' hp (ep.trans pair.1.symm)
  subst p'
  have h2 : q' = q := (C r).F.inj (mem_erase.mp hq').2 (mem_erase.mp hq).2 (eq.trans pair.2.symm)
  subst q'
  obtain ⟨l,hl,z,hz,ne,_,_,el,ez,nl,nz⟩ := (C r).read_neighbors cut good h s ep f
  refine ⟨ea,?_⟩
  rw [ea]
  refine ⟨(C r).axis_line _,(C r).on_axis (mem_erase.mp hq).2 eq,
    (C r).F.track_at (mem_erase.mp hq).2 eq,l,hl,z,hz,
    (C r).on_axis (mem_erase.mp hl).2 el,(C r).on_axis (mem_erase.mp hz).2 ez,ne,
    (C r).F.track_at (mem_erase.mp hl).2 ?_,(C r).F.track_at (mem_erase.mp hz).2 ?_,nl,nz⟩
  · push_cast
    exact el
  · push_cast
    exact ez

theorem signature_at (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (pairs : CoversPairs C) {u : Pt} (h : u ∈ T) :
    nameAt S τ A (center u) = signature C := by
  apply recover_name cut
  · intro p hp q hq e
    obtain ⟨v,pair⟩ := pairs u h p hp q hq e
    obtain ⟨ha,ht⟩ := pair_track C cut good h hp hq pair
    exact ⟨_,_,ht,v.1,v.2,by rw [ha]⟩
  · rintro _ ⟨r,s,rfl⟩
    obtain ⟨p,hp,q,hq,ep,eq,he,_⟩ := (C r).locate h s
    obtain ⟨ha,ht⟩ := pair_track C cut good h hp hq (v := (r,s)) ⟨ep,eq⟩
    exact ⟨p,hp,q,hq,he.symm,_,_,ht,by rw [ha]⟩

theorem slot_equal {s : Bool} {x y : ℝ} (h : slot s x = slot s y) : x = y := by
  have eq := congrArg Label.c h
  cases s <;> simpa [slot,vert,horiz] using eq

include C

theorem shared_label (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {u v : Pt} (hu : u ∈ T) (hv : v ∈ T) (e : center u = center v)
    (r : Rot) (s : Bool) : indexAt (r,s) u = indexAt (r,s) v := by
  obtain ⟨p,hp,q,hq,ep,eq,hc,ha,_⟩ := (C r).locate hu s
  obtain ⟨p',hp',q',hq',ep',eq',hc',ha',_⟩ := (C r).locate hv s
  obtain ⟨_,hl,mq,_,l,hl',_,_,ml,_,_,_,_,nl,_⟩ :=
    pair_track C cut good hu hp hq (v := (r,s)) ⟨ep,eq⟩
  have m' : q' ∈ A p q := by rw [ha]; exact (C r).on_axis (mem_erase.mp hq').2 eq'
  have e' : line p q = line p' q' := hc.symm.trans (e.trans hc')
  have on' : q' ∈ line p q := by rw [e']; exact right_mem_line _ _
  have qeq : q = q' := by
    by_contra ne
    have H : A p q = line p q := by
      exact (line_unique hl mq m' ne).trans
        (line_unique (show IsLine (line p q) from ⟨p,q,(mem_erase.mp hq).1.symm,rfl⟩)
          (right_mem_line _ _) on' ne).symm
    rw [H] at ml
    exact nl.2.2.1 ((point_line cut hp hq hl').mpr
      (line_unique ⟨p,q,(mem_erase.mp hq).1.symm,rfl⟩
        (left_mem_line _ _) ml (mem_erase.mp hl').1.symm))
  subst q'
  exact Int.cast_injective (α := ℝ) (slot_equal (eq.symm.trans eq'))

theorem center_inj (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {u v : Pt} (hu : u ∈ T) (hv : v ∈ T) (e : center u = center v) : u = v :=
  Prod.ext (shared_label C cut good hu hv e .xy false)
    (shared_label C cut good hu hv e .xy true)

#print axioms pair_track
#print axioms signature_at
#print axioms slot_equal
#print axioms shared_label
#print axioms center_inj

end
end OrchardAudit86.Anchor
