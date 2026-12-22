import research.translation.PFixed
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Pencil
open Homogeneous (lift det)
open ProjectiveCubic (Normal dot Independent comb det_cycle det_flip det_repeat det_repeat_right det_repeat_outer)
variable {S : Finset Point} {x y z p q r : Point} {A B C : Set Point} {O P Q : Homogeneous}

def area (p x y : Point) := det (lift p) (lift x) (lift y)

structure Arc (S : Finset Point) (A : Set Point) (x y : Point) : Prop where
  left : x ∈ pointsOn S A
  right : y ∈ pointsOn S A
  ne : x ≠ y
  outside : ∃ p, p ∉ A
  ok : ∀ p, p ∉ A → ∀ u ∈ pointsOn S A, ∀ v ∈ pointsOn S A,
    0 ≤ area p x u * area p x v * (area p y u * area p y v)

variable {u v w : Point}

theorem Arc.symm (h : Arc S A x y) : Arc S A y x :=
  ⟨h.right,h.left,h.ne.symm,h.outside,fun p hp u hu v hv => by
    rw [mul_comm]; exact h.ok p hp u hu v hv⟩

theorem area_flip (p x y) : area p y x = - area p x y := by
  unfold area
  rw [det_cycle,det_flip (lift y),← det_cycle]

theorem fork (a : IsLine A) (b : Arc S A x y) (c : Arc S A x z) (d : Arc S A x w)
    (n : y ≠ z) (m : y ≠ w) : z = w := by
  by_contra e
  obtain ⟨p,hp⟩ := b.outside
  have nz (s t) (hs : s ∈ pointsOn S A) (ht : t ∈ pointsOn S A) (ne : s ≠ t) :
      area p s t ≠ 0 := by
    unfold area
    rw [det_cycle,ne_eq,dl,← line_unique a (mem_pointsOn.mp hs).2 (mem_pointsOn.mp ht).2 ne]
    exact hp
  have pos := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (nz x y b.left b.right b.ne) (nz x z b.left c.right c.ne))
    (nz x w b.left d.right d.ne)) (mul_ne_zero (mul_ne_zero
    (nz y z b.right c.right n) (nz y w b.right d.right m)) (nz z w c.right d.right e)))
  have h := mul_nonneg (mul_nonneg (b.ok p hp z c.right w d.right)
    (c.ok p hp y b.right w d.right)) (d.ok p hp y b.right z c.right)
  rw [area_flip p y z,area_flip p y w,area_flip p z w] at h
  exact pos.not_ge (by convert neg_nonpos.mpr h using 1; ring)

theorem arc_bound (a : IsLine A) (S : Finset Point) (x : Point) :
    ((pointsOn S A).filter (Arc S A x)).card ≤ 2 := by
  let T := (pointsOn S A).filter (Arc S A x)
  by_cases h : T.card ≤ 1
  · exact h.trans (by decide)
  obtain ⟨y,hy,z,hz,n⟩ := one_lt_card.mp (lt_of_not_ge h)
  apply le_trans _ (card_le_two (a := y) (b := z))
  apply card_le_card
  intro w hw
  by_cases e : y = w
  · simp [e]
  have k := fork a (mem_filter.mp hy).2 (mem_filter.mp hz).2 (mem_filter.mp hw).2 n e
  simp [k]

theorem transfer (a : IsLine A) (hx : x ∈ A) (hu : u ∈ A) (p q : Point) :
    area p x u * dot (row A) (lift q) = area q x u * dot (row A) (lift p) := by
  simpa only [area,(rm a).mpr hx,(rm a).mpr hu,mul_zero,add_zero] using
    ProjectiveCubic.dot_det (row A) (lift p) (lift x) (lift u) (lift q)

theorem arc_of_base (a : IsLine A) (e : p ∉ A) (hx : x ∈ A) (hy : y ∈ A) (n : x ≠ y)
    (h : Regular S p x q) (k : Regular S p y r) (b : Dual.IsBase S p x r) :
    Arc S A x y := by
  refine ⟨mem_pointsOn.mpr ⟨h.q_mem,hx⟩,mem_pointsOn.mpr ⟨k.q_mem,hy⟩,n,⟨p,e⟩,?_⟩
  intro t _ u hu v hv
  obtain ⟨su,ua⟩ := mem_pointsOn.mp hu
  obtain ⟨sv,va⟩ := mem_pointsOn.mp hv
  have z := Direction.adjacent b su sv
  obtain ⟨d,ed⟩ := exists_param k.pq k.col
  have dn : d ≠ 0 := by
    intro eq
    exact k.pr (by rw [ed,eq,along_zero])
  have f (s) : Dual.val s (Dual.cross p r) = area p y s * d := by
    rw [ed,Dual.val_cross,area,Homogeneous.det_lift]
    unfold along; dsimp; ring
  have eq (s) : Dual.val s (Dual.cross p x) = area p x s := by
    rw [Dual.val_cross,area,Homogeneous.det_lift]
  simp only [Direction.side,f,eq] at z
  have h1 : 0 ≤ area p x u * area p x v * (area p y u * area p y v) := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero dn)
    convert z using 1; ring
  have pn := (rm a).not.mpr e
  apply nonneg_of_mul_nonneg_left _ (show 0 < dot (row A) (lift p)^4 from
    by rw [show 4 = 2*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ pn))
  rw [show ∀ i j k l m : ℝ, i*j*(k*l)*m^4 = i*m*(j*m)*(k*m*(l*m)) by intros; ring,
    transfer a hx ua,transfer a hx va,transfer a hy ua,transfer a hy va]
  convert mul_nonneg h1 (sq_nonneg (dot (row A) (lift t)^2)) using 1; ring

theorem next_unique (a : IsLine A) (b : Arc S A x y) (c : Arc S A y z)
    (d : Arc S A y w) (n : x ≠ z) (m : x ≠ w) : z = w := fork a b.symm c d n m

end Orchard.RealRows.TheoremC.Pencil
