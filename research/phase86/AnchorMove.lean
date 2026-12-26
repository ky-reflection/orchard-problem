import research.phase86.AnchorDisks

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep APGeo
variable {S : Finset Point} {τ : ℝ} {p q l r : Point}
  {L : Set Point} {f g : Track} {i j : ℤ}

def Migrates (S : Finset Point) (τ : ℝ) (f g : Track) :=
  ∀ p q L i, LocalTrack S τ p q L f i → ∃ j, LocalTrack S τ p q L g j

theorem shift_migrates (e : ∀ k : ℤ, ∀ p, f.At (i+k) p → g.At (j+k) p) :
    Migrates S τ f g := by
  intro p q L t h
  obtain ⟨a,b,c,u,hu,v,hv,mu,mv,ne,x,y,lu,lv⟩ := h
  refine ⟨j+(t-i),a,b,e (t-i) q (by rwa [show i+(t-i)=t by omega]),
    u,hu,v,hv,mu,mv,ne,?_,?_,lu,lv⟩
  · rw [show j+(t-i)-1=j+(t-1-i) by omega]
    exact e _ _ (by rwa [show i+(t-1-i)=t-1 by omega])
  · rw [show j+(t-i)+1=j+(t+1-i) by omega]
    exact e _ _ (by rwa [show i+(t+1-i)=t+1 by omega])

theorem unflip_migrates (e : Migrates S τ f g.flip) : Migrates S τ f g := by
  intro p q L t h
  obtain ⟨j,a,b,c,u,hu,v,hv,mu,mv,ne,x,y,lu,lv⟩ := e p q L t h
  rw [Track.flip_at] at c x y
  refine ⟨-j,a,b,c,v,hv,u,hu,mv,mu,ne.symm,?_,?_,lv,lu⟩
  · rwa [show -j-1=-(j+1) by omega]
  · rwa [show -j+1=-(j-1) by omega]

theorem axis_transfer (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (a : LocalTrack S τ p q L f i) (b : LocalTrack S τ p q L g j) :
    Migrates S τ f g := by
  obtain ⟨hL,mq,hqf,l,hl,r,hr,el,er,ne,lf,rf,nl,nr⟩ := a
  obtain ⟨_,_,hqg,u,hu,v,hv,eu,ev,nu,ug,vg,lu,lv⟩ := b
  have avoid : p ∉ L := by
    intro mp
    have e : line p q = line p l :=
      (line_unique hL mp mq (mem_erase.mp hq).1.symm).symm.trans
        (line_unique hL mp el (mem_erase.mp hl).1.symm)
    exact nl.2.2.1 ((point_line cut hp hq hl).mpr e)
  have neq : slope τ p l ≠ slope τ p r :=
    fun eq => ne (on_axis_unique cut hp hL avoid hl hr el er eq)
  have pick (w : Point) (hw : w ∈ S.erase p) (ew : w ∈ L)
      (nw : Neighbors (columns S τ p) (slope τ p q) (slope τ p w)) :
      w = l ∨ w = r := by
    rcases third_neighbor nl nr neq nw with h|h
    · exact .inl (on_axis_unique cut hp hL avoid hw hl ew el h)
    exact .inr (on_axis_unique cut hp hL avoid hw hr ew er h)
  rcases pick u hu eu lu with e|e
  · subst u
    have h := (pick v hv ev lv).resolve_left nu.symm
    subst v
    exact shift_migrates (fun k _ h => Track.move lf hqf rf ug hqg vg ne k h)
  · subst u
    have h := (pick v hv ev lv).resolve_right nu.symm
    subst v
    have gl : g.flip.At (-j-1) l := by rw [Track.flip_at,show -(-j-1)=j+1 by omega]; exact vg
    have gq : g.flip.At (-j) q := by rw [Track.flip_at,neg_neg]; exact hqg
    have gr : g.flip.At (-j+1) r := by rw [Track.flip_at,show -(-j+1)=j-1 by omega]; exact ug
    exact unflip_migrates (shift_migrates (fun k _ h => Track.move lf hqf rf gl gq gr ne k h))


/-- A frame reads the intended normalized labels on its two families. -/
def Reads (F : Frame S) (s : Bool) :=
  ∀ q ∈ S, ∀ i : ℤ, (F.track s).At i q → F.lab q = slot s i

theorem transported_order {F : Frame S} {s : Bool}
    (cut : Cut S τ) (hp : p ∈ S) (hq : q ∈ S.erase p)
    (read : Reads F s)
    (sub : ∀ z ∈ S, ∀ x, F.lab z = slot s x → z ∈ L)
    (loc : LocalTrack S τ p q L (F.track s) i) :
    F.lab q = slot s i ∧ UnitAt (F.values s) i := by
  obtain ⟨hL,mq,tq,l,hl,r,hr,ml,mr,_,tl,tr,nl,nr⟩ := loc
  have avoid : p ∉ L := by
    intro mp
    have e : line p q = line p l :=
      (line_unique hL mp mq (mem_erase.mp hq).1.symm).symm.trans
        (line_unique hL mp ml (mem_erase.mp hl).1.symm)
    exact nl.2.2.1 ((point_line cut hp hq hl).mpr e)
  have qeq := read q (mem_erase.mp hq).2 i tq
  have leq := read l (mem_erase.mp hl).2 _ tl
  have req := read r (mem_erase.mp hr).2 _ tr
  push_cast at leq req
  obtain ⟨d,e⟩ := real_map cut hp hq (F.read (mem_erase.mp hq).2 qeq)
  obtain ⟨d',e'⟩ := real_map cut hp hl (F.read (mem_erase.mp hl).2 leq)
  let t := F.track s
  let m : M := ⟨t.a p,t.b p 0,t.c τ p,t.d τ p 0,map_det d d' e e' nl.2.2.1⟩
  have cov : Covers m (F.values s) (columns S τ p) := by
    intro a ha
    obtain ⟨z,hz,ez⟩ := (F.mem_values s a).mp ha
    have ne : z ≠ p := fun he => avoid (he ▸ sub z hz a ez)
    have hz' := mem_erase.mpr ⟨ne,hz⟩
    exact ⟨_,mem_image_of_mem (slope τ p) hz',(real_map cut hp hz' (F.read hz ez)).2⟩
  have mq' := (F.mem_values _ _).mpr ⟨q,(mem_erase.mp hq).2,qeq⟩
  exact ⟨qeq,
    order_pullback cov mq' ((F.mem_values _ _).mpr ⟨l,(mem_erase.mp hl).2,leq⟩) e e' nl,
    order_pullback cov mq' ((F.mem_values _ _).mpr ⟨r,(mem_erase.mp hr).2,req⟩) e
      (real_map cut hp hr (F.read (mem_erase.mp hr).2 req)).2 nr⟩

#print axioms shift_migrates
#print axioms unflip_migrates
#print axioms axis_transfer
#print axioms transported_order
end
end OrchardAudit86.Anchor
