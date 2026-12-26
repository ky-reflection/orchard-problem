import research.phase86.Transport

namespace OrchardAudit86.Chart
open Orchard Orchard.Homogeneous Orchard.ProjectiveCubic Orchard.RealRows.TheoremC Finset
noncomputable section
open scoped Classical

theorem shear_valid {p : Homogeneous} (h : p.Valid) (u v : ℝ) : (p.shear u v).Valid := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  by_cases x : p.x = 0
  · by_cases y : p.y = 0
    · exact .inr (.inr (by simpa [shear,den,x,y] using h))
    exact .inr (.inl y)
  exact .inl x

def move (u v : ℝ) (p : Homogeneous) : Homogeneous :=
  if h : p.Valid then (p.shear u v).scale (exists_normal (shear_valid h u v)).choose else p

theorem spec (u v : ℝ) {p : Homogeneous} (h : Normal p) :
    Normal (move u v p) ∧ ∃ a : ℝ, a ≠ 0 ∧ move u v p = (p.shear u v).scale a := by
  have e := exists_normal (shear_valid h.valid u v)
  rw [move,dite_eq_left h.valid]
  exact ⟨e.choose_spec.2,_,e.choose_spec.1,rfl⟩

theorem inverse (u v : ℝ) {p : Homogeneous} (h : Normal p) :
    move (-u) (-v) (move u v p) = p := by
  obtain ⟨m,a,_,e⟩ := spec u v h
  obtain ⟨n,b,_,f⟩ := spec (-u) (-v) m
  conv_rhs at f => rw [e,shear_scale,cancel,scale_scale]
  exact (normal_unique h n f).symm

theorem inv' (u v : ℝ) {p : Homogeneous} (h : Normal p) :
    move u v (move (-u) (-v) p) = p := by
  simpa using inverse (-u) (-v) h

theorem inj (u v : ℝ) {p q : Homogeneous} (hp : Normal p) (hq : Normal q)
    (e : move u v p = move u v q) : p = q := by
  rw [← inverse u v hp,← inverse u v hq,e]

variable {C G : Curve} {u v : ℝ}
namespace Pull
variable (h : Pull u v C G)

def send (p : Pt G) : Pt C where
  rep := move u v p.rep
  normal := (spec u v p.normal).1
  zero := by
    obtain ⟨a,_,e⟩ := (spec u v p.normal).2
    rw [e,value_scale,← h,p.zero,mul_zero]
  smooth := by
    obtain ⟨a,ha,e⟩ := (spec u v p.normal).2
    rw [e]
    apply Smooth.scale _ ha
    obtain ⟨q,hq⟩ := p.smooth
    exact ⟨q.shear u v,by rwa [← h.polar]⟩

theorem injective : Function.Injective h.send := by
  intro p q e
  exact Pt.ext (inj u v p.normal q.normal (congrArg Pt.rep e))

theorem onto : Function.Surjective h.send := by
  intro p
  exact ⟨h.reverse.send p,Pt.ext (inv' u v p.normal)⟩

theorem tangent (p q : Pt G) :
    D C.F (h.send p).rep (h.send q).rep = 0 ↔ D G.F p.rep q.rep = 0 := by
  obtain ⟨a,ha,e⟩ := (spec u v p.normal).2
  obtain ⟨b,hb,f⟩ := (spec u v q.normal).2
  change D _ (move u v _) (move u v _) = 0 ↔ _
  rw [e,f,D_scale,D_scale_right,← h.polar]
  simp [ha,hb]

theorem triple {p q r : Pt G} (t : Triple p q r) :
    Triple (h.send p) (h.send q) (h.send r) := by
  constructor
  · obtain ⟨a,_,e⟩ := (spec u v p.normal).2
    obtain ⟨b,_,f⟩ := (spec u v q.normal).2
    obtain ⟨c,_,g⟩ := (spec u v r.normal).2
    change det (move u v _) (move u v _) (move u v _) = 0
    rw [e,f,g,det_scale,det_shear,t.line,mul_zero]
  · exact fun e => (h.tangent _ _).mpr (t.first (h.injective e))
  · exact fun e => (h.tangent _ _).mpr (t.second (h.injective e))
  · exact fun e => (h.tangent _ _).mpr (t.third (h.injective e))
  intro e f z hz
  obtain ⟨w,rfl⟩ := h.onto z
  exact congrArg h.send (t.flex (h.injective e) (h.injective f) w ((h.tangent _ _).mp hz))

theorem star_map (p q : Pt G) : star (h.send p) (h.send q) = h.send (star p q) :=
  star_eq_iff.mpr (h.triple (triple_star p q))

end Pull

theorem parent_image (u v : ℝ) {H : Finset Homogeneous} (h : RealParent H) :
    RealParent (H.image (move (-u) (-v))) := by
  obtain ⟨C,B,n,_,closed,rfl⟩ := h
  obtain ⟨G,e⟩ := pull_exists C u v
  have z : ∀ a ∈ B.image e.reverse.send, ∀ b ∈ B.image e.reverse.send,
      star a b ∈ B.image e.reverse.send := by
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    rw [e.reverse.star_map]
    exact mem_image_of_mem _ (closed _ hp _ hq)
  refine ⟨G,_,n.image _,translate (n.image _) z,z,?_⟩
  rw [image_image,image_image]
  rfl

#print axioms inverse
#print axioms Pull.star_map
#print axioms parent_image
end
end OrchardAudit86.Chart
