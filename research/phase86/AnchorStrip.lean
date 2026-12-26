import research.phase86.AnchorContinue

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep Hole APGeo
variable {S : Finset Point} {τ : ℝ} {V : Finset (Set Point)}
    {A : Point → Point → Set Point} {T : Finset Pt}
    {center : Pt → Set Point} {blocked : View → Pt → Prop} {r : Rot}

def Slide (r : Rot) (u v : Pt) :=
  coord (first r) v + coord (second r) v = coord (first r) u + coord (second r) u ∧
  (coord (first r) v = coord (first r) u + 1 ∨ coord (first r) v = coord (first r) u - 1)

/-- Local data on just one additional ring. The new column need not belong
to V or T. No propagation to that column is postulated. -/
def SecondRing (C : RealChart S V τ A T center blocked r) : Prop :=
  ∀ u ∈ T, ∀ v, Slide r u v →
    UnitAt (X C.F.labels) (xval r v) ∧ UnitAt (Y C.F.labels) (yval r v) ∧
    ∃ p ∈ S, ∃ q ∈ S.erase p, ∃ x ∈ S.erase p,
      C.F.lab p = APGeo.diag (xval r u+yval r u) ∧
      C.F.lab q = vert (xval r u) ∧ C.F.lab x = vert (xval r v) ∧
      Neighbors (columns S τ p) (slope τ p q) (slope τ p x)

theorem same_third {F : Frame S} {p x y : Point} {u v : ℝ}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (ep : F.lab p = APGeo.diag (u+v)) (ex : F.lab x = vert u) (ey : F.lab y = horiz v) :
    p ≠ x ∧ p ≠ y ∧ x ≠ y ∧ line p x = line x y ∧ line p y = line x y := by
  have px : p ≠ x := by
    intro e
    have h := congrArg Label.b (ep.symm.trans ((congrArg F.lab e).trans ex))
    norm_num [APGeo.diag,vert] at h
  have py : p ≠ y := by
    intro e
    have h := congrArg Label.a (ep.symm.trans ((congrArg F.lab e).trans ey))
    norm_num [APGeo.diag,horiz] at h
  have xy : x ≠ y := fun e => slot_ne true u v (ex.symm.trans ((congrArg F.lab e).trans ey))
  have m := F.joins hx hy hp ex ey (by rw [ep]; simp [hits,APGeo.diag])
  have L : IsLine (line x y) := ⟨x,y,xy,rfl⟩
  exact ⟨px,py,xy,(line_unique L m (left_mem_line _ _) px).symm,
      (line_unique L m (right_mem_line _ _) py).symm⟩

theorem extend_one (C : RealChart S V τ A T center blocked r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (through : Through S V A)
    (coh : Coherent S V A) (ring₂ : SecondRing C)
    {u v : Pt} (hu : u ∈ T) (slide : Slide r u v)
    {n : ℕ} (deep : Deep S V τ (n+1) (center u)) :
    v ∈ T ∧ Deep S V τ n (center v) := by
  obtain ⟨ux,uy,p,hp,q,hq,x,hx,ep,eq,ex,adj⟩ := ring₂ u hu v slide
  have sum_eq : xval r v + yval r v = xval r u + yval r u := by
    unfold xval yval
    exact_mod_cast slide.1
  obtain ⟨he,_⟩ := (C.group u).mp hu
  let M := C.ringAt u he
  have qt : M.p = q := C.F.inj M.fy.hp (mem_erase.mp hq).2 (M.fx.eq.trans eq.symm)
  have ey : C.F.lab M.q = horiz (yval r u) := M.fy.eq
  have old := same_third hp (mem_erase.mp hq).2 M.fx.hp ep eq ey
  have l₀ : center u = line q M.q := (C.column u he).trans (congrArg (fun t => line t M.q) qt)
  have lq : center u = line p q := l₀.trans old.2.2.2.1.symm
  have lr : center u = line p M.q := l₀.trans old.2.2.2.2.symm
  have hr := mem_erase.mpr ⟨old.2.1.symm,M.fx.hp⟩
  have vo : center u ∈ V := deep_mem deep
  have vq : line p q ∈ V := lq ▸ vo
  have vr : line p M.q ∈ V := lr ▸ vo
  have hs := C.selects u he
  change A M.p M.q = C.axis false ∧ A M.q M.p = C.axis true at hs
  rw [qt] at hs
  have aa : A p q = C.axis true := by
    exact (coh p hp M.q M.fx.hp q hq old.2.2.1 vq
      (old.2.2.2.1.trans (swap_line old.2.2.1).symm)).trans hs.2
  have ab : A p M.q = C.axis false :=
    (coh p hp q (mem_erase.mp hq).2 M.q hr old.2.2.1.symm vr old.2.2.2.2).trans hs.1
  obtain ⟨y,hy,fy⟩ := mem_image.mp (mem_Y.mp uy.1.1)
  have ne := same_third hp (mem_erase.mp hx).2 hy (sum_eq.symm ▸ ep) ex fy
  have hym := mem_erase.mpr ⟨ne.2.1.symm,hy⟩
  have link : Linked S τ (center u) (line p x) := ⟨p,hp,q,hq,x,hx,lq,rfl,adj⟩
  have next := deep.2 _ link
  have nv := deep_mem next
  have nv' : line p y ∈ V := ne.2.2.2.2.symm ▸ (ne.2.2.2.1 ▸ nv : line x y ∈ V)
  have tx : A p x = C.axis true := by
    refine (axis_next cut prop through hp hq hx vq nv adj ?_).trans aa
    rw [aa]
    exact C.on_axis (s := true) (mem_erase.mp hx).2 ex
  have ty : A p y = C.axis false := by
    have nr : Neighbors (columns S τ p) (slope τ p M.q) (slope τ p y) := by
      rw [(point_line cut hp hr hq).mpr (lr.symm.trans lq),
          (point_line cut hp hym hx).mpr (ne.2.2.2.2.trans ne.2.2.2.1.symm)]
      exact adj
    refine (axis_next cut prop through hp hr hym vr nv' nr ?_).trans ab
    rw [ab]
    exact C.on_axis (s := false) hy fy
  have ax : A y x = C.axis true :=
    (coh p hp y hy x hx ne.2.2.1 nv (ne.2.2.2.1.trans (swap_line ne.2.2.1).symm)).symm.trans tx
  have ay : A x y = C.axis false :=
    (coh p hp x (mem_erase.mp hx).2 y hym ne.2.2.1.symm nv' ne.2.2.2.2).symm.trans ty
  obtain ⟨hv,cv⟩ := receive_diag C cut good (v := v) (mem_erase.mp hx).2 hy hp ex fy
    (sum_eq.symm ▸ ep) (ne.2.2.2.1 ▸ nv) ax ay ux uy
  rw [cv,← ne.2.2.2.1]
  exact ⟨hv,next⟩

#print axioms same_third
#print axioms extend_one

end
end OrchardAudit86.Anchor
