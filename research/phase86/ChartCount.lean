import research.phase86.TransportStar

namespace OrchardAudit86.Chart
open Finset Orchard Orchard.Homogeneous Orchard.ProjectiveCubic Orchard.RealRows.TheoremC
noncomputable section
open scoped Classical

abbrev Cloud := Finset Homogeneous
def standard (S : Cloud) := ∀ p ∈ S, Normal p
def clean (S : Cloud) (u v : ℝ) := ∀ p ∈ S, p.den u v ≠ 0
def flatten (u v : ℝ) (p : Homogeneous) := p.affine u v

/-- Each exact three-point line contains six ordered pairs of distinct points. -/
def t₃ (S : Cloud) :=
  (S.offDiag.filter fun a => (S.filter fun r => det a.1 a.2 r = 0).card = 3).card / 6
def loss (S : Cloud) := S.card.choose 2 - 3*t₃ S
def distance (S H : Cloud) := (S \ H).card + (H \ S).card

variable {S H : Cloud} {u v : ℝ}

theorem good_chart (s : standard S) : ∃ u v, clean S u v := by
  obtain ⟨u,v,e⟩ := exists_chart (fun a : S => a.val) (fun a => (s _ a.property).valid)
  exact ⟨u,v,fun p hp => e ⟨p,hp⟩⟩

theorem clean.inj (c : clean S u v) (s : standard S) : Set.InjOn (flatten u v) ↑S := by
  intro p hp q hq e
  obtain ⟨a,_,ha⟩ := (affine_eq_iff (c _ hp) (c _ hq)).mp e
  exact (normal_unique (s _ hq) (s _ hp) ha).symm

theorem clean.count (c : clean S u v) (s : standard S) (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
    (pointsOn (S.image (flatten u v)) (line (flatten u v p) (flatten u v q))).card =
    (S.filter fun r => det p q r = 0).card := by
  have e : pointsOn (S.image (flatten u v)) (line (flatten u v p) (flatten u v q)) =
      (S.filter fun r => det p q r = 0).image (flatten u v) := by
    ext x
    rw [mem_pointsOn,mem_image,mem_image]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,h⟩
      exact ⟨r,mem_filter.mpr ⟨hr,(collinear_affine_iff (c p hp) (c q hq) (c r hr)).mp h⟩,rfl⟩
    rintro ⟨r,m,rfl⟩
    obtain ⟨hr,h⟩ := mem_filter.mp m
    exact ⟨⟨r,hr,rfl⟩,(collinear_affine_iff (c p hp) (c q hq) (c r hr)).mpr h⟩
  rw [e]
  exact card_image_of_injOn ((c.inj s).mono (filter_subset _ _))

theorem clean.exact (c : clean S u v) (s : standard S) :
    triples (S.image (flatten u v)) = t₃ S := by
  let f := flatten u v
  have inj := c.inj s
  let T := S.image f
  have e : (S.offDiag.filter fun a => (S.filter fun r => det a.1 a.2 r = 0).card = 3).card =
      6 * triples T := by
    rw [six_mul_triples]
    apply card_bij (fun a _ => (f a.1,f a.2))
    · rintro ⟨p,q⟩ h
      obtain ⟨m,k⟩ := mem_filter.mp h
      obtain ⟨hp,hq,d⟩ := mem_offDiag.mp m
      have ne : f p ≠ f q := fun eq => d (inj hp hq eq)
      exact mem_linePairs.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hq,ne,
        mem_tripleLines.mpr ⟨⟨_,_,ne,rfl⟩,(c.count s _ hp _ hq).trans k⟩⟩
    · intro a ha b hb e
      obtain ⟨p,q,_⟩ := mem_offDiag.mp (mem_filter.mp ha).1
      obtain ⟨r,t,_⟩ := mem_offDiag.mp (mem_filter.mp hb).1
      exact Prod.ext (inj p r (congrArg Prod.fst e)) (inj q t (congrArg Prod.snd e))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq,ne,m⟩ := mem_linePairs.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show p ∈ S.image f from hp)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show q ∈ S.image f from hq)
    have n : x ≠ y := fun e => ne (congrArg f e)
    exact ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,n⟩,
      (c.count s _ hx _ hy).symm.trans (mem_tripleLines.mp m).2⟩,rfl⟩
  rw [t₃,e,Nat.mul_div_cancel_left _ (by decide)]

theorem clean.lifted (c : clean S u v) (s : standard S) :
    (S.image (flatten u v)).image lift = S.image (move u v) := by
  rw [image_image]
  apply image_congr
  intro p hp
  obtain ⟨m,a,_,e⟩ := spec u v (s p hp)
  rw [← scale_lift_affine (c _ hp),scale_scale] at e
  exact normal_unique (normal_lift _) m e

theorem distance_le (S H : Cloud) (f : Homogeneous → Homogeneous) :
    distance (S.image f) (H.image f) ≤ distance S H := by
  have le (A B : Cloud) : (A.image f \ B.image f).card ≤ (A \ B).card := by
    apply le_trans _ (card_image_le (f := f))
    apply card_le_card
    intro y hy
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun h => n (mem_image_of_mem _ h)⟩)
  exact Nat.add_le_add (le _ _) (le _ _)

theorem back_set (u v : ℝ) (s : standard S) :
    (S.image (move u v)).image (move (-u) (-v)) = S := by
  rw [image_image]
  exact (image_congr (s := S) (f := move (-u) (-v) ∘ move u v) (g := id)
    (fun p hp => inverse u v (s p hp))).trans image_id

#print axioms clean.exact
#print axioms clean.lifted
#print axioms distance_le
#print axioms back_set
end
end OrchardAudit86.Chart
