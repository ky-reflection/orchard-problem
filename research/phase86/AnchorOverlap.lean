import research.phase86.AnchorMove

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T U : Finset Pt}
    {L M : Pt → Set Point} {b c : View → Pt → Prop}

variable (C : Charts S V τ A T L b) (E : Charts S V τ A U M c)

def trackAt (v : View) := (C v.1).F.track (!v.2)
def axisAt (v : View) := (C v.1).axis (!v.2)

theorem witness_at (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {u : Pt} (hu : u ∈ T) (v : View) :
    ∃ p ∈ S, ∃ q ∈ S.erase p, L u = line p q ∧ A p q = axisAt C v ∧
      LocalTrack S τ p q (A p q) (trackAt C v) (indexAt v u) := by
  obtain ⟨p,hp,q,hq,ep,eq,e,_⟩ := (C v.1).locate hu v.2
  exact ⟨p,hp,q,hq,e,pair_track C cut good hu hp hq (v:=v) ⟨ep,eq⟩⟩

theorem axis_transfer_at (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (align : Aligned C) {u v : Pt} (hu : u ∈ T) (hv : v ∈ U) (same : L u = M v)
    {w : Pt} (hw : w ∈ T) (k : View) :
    ∃ p ∈ S, ∃ q ∈ S.erase p, L w = line p q ∧ A p q = axisAt E k ∧
      ∃ i : ℤ, LocalTrack S τ p q (axisAt E k) (trackAt E k) i := by
  obtain ⟨p,hp,q,hq,lineEq,ea,hE⟩ := witness_at E cut good hv k
  obtain ⟨j,pair⟩ := covers C good align u hu p hp q hq (same.trans lineEq).symm
  obtain ⟨ec,hC⟩ := pair_track C cut good hu hp hq pair
  have e : axisAt C j = axisAt E k := ec.symm.trans ea
  obtain ⟨x,hx,y,hy,he,ax,ht⟩ := witness_at C cut good hw j
  obtain ⟨i,h⟩ := axis_transfer cut hp hq hC hE x y _ _ ht
  exact ⟨x,hx,y,hy,he,ax.trans e,i,(ax.trans e) ▸ h⟩

theorem slot_transfer_at (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (align : Aligned C) {u v : Pt} (hu : u ∈ T) (hv : v ∈ U) (same : L u = M v)
    {w : Pt} (hw : w ∈ T) (s : Bool) (rd : Reads (E .xy).F (!s)) :
    ∃ p ∈ S, ∃ q ∈ S.erase p, L w = line p q ∧ A p q = (E .xy).axis (!s) ∧
      ∃ i : ℤ, (E .xy).F.lab q = slot (!s) i ∧ UnitAt ((E .xy).F.values (!s)) i := by
  obtain ⟨p,hp,q,hq,he,ea,i,ht⟩ := axis_transfer_at C E cut good align hu hv same hw (.xy,s)
  exact ⟨p,hp,q,hq,he,ea,i,transported_order cut hp hq rd
    (fun _ hz _ eq => (E .xy).on_axis hz eq) ht⟩

/-- Normalized original labels can be read back from a representation in
the integer slots. The third coordinate uses the cyclically rotated frame. -/
def Faithful : Prop :=
  (∀ s, Reads (C .xy).F s) ∧
  ∀ q ∈ S, ∀ i : ℤ, ((C .yz).F.track false).At i q →
    (C .xy).F.lab q = APGeo.diag (-(i:ℝ))

theorem with_third (D : RealChart S V τ A U M c .xy) (cut : Cut S τ)
    (good : V ⊆ tripleLines S) (coh : Coherent S V A) {l : Set Point} (hl : l ∈ V)
    {p q x y z : Point} (hp : p ∈ S) (hx : x ∈ S.erase p) (px : l = line p x)
    (ax : A p x = D.axis true) {i : ℤ} (ex : D.F.lab x = vert i)
    (ux : UnitAt (X D.F.labels) i)
    (hq : q ∈ S) (hy : y ∈ S.erase q) (qy : l = line q y)
    (ay : A q y = D.axis false) {j : ℤ} (ey : D.F.lab y = horiz j)
    (uy : UnitAt (Y D.F.labels) j)
    (hz : z ∈ S) (mz : z ∈ l) {d : ℝ} (ez : D.F.lab z = APGeo.diag d) :
    ∃ v ∈ U, M v = l := by
  have nxy : x ≠ y := fun eq => slot_ne true (i:ℝ) (j:ℝ)
    (ex.symm.trans ((congrArg D.F.lab eq).trans ey))
  have nzx : z ≠ x := by
    intro eq
    have e := congrArg Label.b (ez.symm.trans ((congrArg D.F.lab eq).trans ex))
    norm_num [APGeo.diag,vert] at e
  have nzy : z ≠ y := by
    intro eq
    have e := congrArg Label.a (ez.symm.trans ((congrArg D.F.lab eq).trans ey))
    norm_num [APGeo.diag,horiz] at e
  have mx : x ∈ l := by rw [px]; exact right_mem_line _ _
  have my : y ∈ l := by rw [qy]; exact right_mem_line _ _
  have eq := line_unique (mem_tripleLines.mp (good hl)).1 mx my nxy
  have tx : A y x = D.axis true :=
    (coh p hp y (mem_erase.mp hy).2 x hx nxy (px ▸ hl)
      (px.symm.trans (eq.trans (swap_line nxy).symm))).symm.trans ax
  have ty : A x y = D.axis false :=
    (coh q hq x (mem_erase.mp hx).2 y hy nxy.symm (qy ▸ hl)
      (qy.symm.trans eq)).symm.trans ay
  let t : Pt := (i,j)
  have el := D.complete t x y (mem_erase.mp hx).2 (mem_erase.mp hy).2 ex ey (eq ▸ hl) ty tx
  let R := D.ringAt t el
  have rx : R.p = x := D.F.inj R.fy.hp (mem_erase.mp hx).2 (R.fx.eq.trans ex.symm)
  have ry : R.q = y := D.F.inj R.fx.hp (mem_erase.mp hy).2 (R.fy.eq.trans ey.symm)
  have et : M t = l := (D.column _ el).trans ((congrArg₂ line rx ry).trans eq.symm)
  refine ⟨t,(D.group t).mpr ⟨el,?_⟩,et⟩
  rcases patch_dichotomy (R.patch cut) D.F.norm ux uy with h|h
  · exact h
  have mr : R.m ∈ l := by
    rw [eq]
    exact D.F.joins (mem_erase.mp hx).2 (mem_erase.mp hy).2 R.h₀ ex ey R.center
  have rne : R.m ≠ x := by
    intro h'
    change D.F.lab R.m = APGeo.rev _ at h
    have e := congrArg Label.b (h.symm.trans ((congrArg D.F.lab h').trans ex))
    norm_num [APGeo.rev,vert] at e
  have sne : R.m ≠ y := by
    intro h'
    change D.F.lab R.m = APGeo.rev _ at h
    have e := congrArg Label.a (h.symm.trans ((congrArg D.F.lab h').trans ey))
    norm_num [APGeo.rev,horiz] at e
  rw [eq] at mz mr
  have m := exact_three (mem_erase.mp hx).2 (mem_erase.mp hy).2 hz nxy nzx.symm nzy.symm
    (eq ▸ good hl) mz R.h₀ mr
  have rz := (m.resolve_left rne).resolve_left sne
  change D.F.lab R.m = APGeo.rev _ at h
  have e := congrArg Label.b (h.symm.trans ((congrArg D.F.lab rz).trans ez))
  norm_num [APGeo.rev,APGeo.diag] at e

theorem all_centers (cut : Cut S τ) (good : V ⊆ tripleLines S) (coh : Coherent S V A)
    (sync : Aligned C) (read : Faithful E)
    {u v : Pt} (hu : u ∈ T) (hv : v ∈ U) (same : L u = M v) :
    T.image L ⊆ U.image M := by
  intro l hl
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
  obtain ⟨p,hp,x,hx,px,ax,i,ex,ux⟩ := slot_transfer_at C E cut good sync hu hv same hw false
    (read.1 true)
  obtain ⟨q,hq,y,hy,qy,ay,j,ey,uy⟩ := slot_transfer_at C E cut good sync hu hv same hw true
    (read.1 false)
  obtain ⟨r,_,z,hz,rz,_,k,hk⟩ := axis_transfer_at C E cut good sync hu hv same hw (.yz,true)
  have mz : z ∈ L w := by rw [rz]; exact right_mem_line _ _
  have ez := read.2 z (mem_erase.mp hz).2 k hk.2.2.1
  obtain ⟨hm,_⟩ := ((C .xy).group w).mp hw
  have hg := (C .xy).genuine _ hm
  exact mem_image.mpr (with_third (E .xy) cut good coh hg hp hx px ax
    (i:=i) ex ux hq hy qy ay (j:=j) ey uy (mem_erase.mp hz).2 mz ez)

#print axioms witness_at
#print axioms axis_transfer_at
#print axioms slot_transfer_at
#print axioms with_third
#print axioms all_centers
end
end OrchardAudit86.Anchor
