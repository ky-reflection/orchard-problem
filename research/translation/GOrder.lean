import research.translation.TheoremC

/-! Projective order is expressed by separation of two pairs. The
invariant uses all original directions, before any affine restriction. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace Direction
open Orchard.Dual (val cross Weak IsBase opposite)

variable {S A : Finset Point} {p q r u v : Point} {d : Run}

def side (p u v q : Point) := val u (cross p q) * val v (cross p q)

private theorem weak_mul {a b : Homogeneous} (ha : Weak S A a) (hb : Weak S A b)
    (hu : u ∈ S) : 0 ≤ val u a * val u b := by
  have h := ha u hu
  have k := hb u hu
  unfold Orchard.Dual.signed at h k
  split at h <;> rename_i e
  · rw [ite_eq_left e] at k
    exact mul_nonneg h k
  rw [ite_eq_right e] at k
  simpa using mul_nonneg h k

/-- In the full pencil there cannot be two other directions separating
these consecutive columns. Equality allows coincidence with an endpoint. -/
theorem adjacent (h : IsBase S p q r) (hu : u ∈ S) (hv : v ∈ S) :
    0 ≤ side p u v q * side p u v r := by
  obtain ⟨A,f⟩ := h
  have hq := f.tri.vertex f.first f.second f.pq
  have hr := f.tri.vertex f.first f.third f.pr
  have aux {a b : Homogeneous} (ha : Weak S A a) (hb : Weak S A b) :
      0 ≤ (val u a * val v a) * (val u b * val v b) := by
    rw [mul_mul_mul_comm]
    exact mul_nonneg (weak_mul ha hb hu) (weak_mul ha hb hv)
  unfold side
  rcases hq with hq|hq <;> rcases hr with hr|hr <;>
    simpa only [Orchard.Dual.val_opposite,neg_mul_neg] using aux hq hr

private theorem same_column (h : Regular S p q r) (u v : Point) :
    0 ≤ side p u v q * side p u v r := by
  obtain ⟨t,ht⟩ := exists_param h.pq h.col
  have e (x) : val x (cross p r) = t * val x (cross p q) := by
    rw [ht,Orchard.Dual.val_cross,Orchard.Dual.val_cross]
    unfold along
    dsimp
    ring
  unfold side
  rw [e u,e v]
  convert sq_nonneg (t*val u (cross p q)*val v (cross p q)) using 1
  ring

private theorem chain {a b c : ℝ} (hab : 0 ≤ a*b) (hbc : 0 ≤ b*c) (hb : b ≠ 0) :
    0 ≤ a*c := by
  have e := mul_nonneg hab hbc
  rw [show a*b*(b*c) = (a*c)*b^2 by ring] at e
  exact nonneg_of_mul_nonneg_left e (sq_pos_of_ne_zero hb)

theorem interval (h : d.Valid S p) (ht : d.Traced S p)
    (hu : u ∈ S.erase p) (hv : v ∈ S.erase p) (nu : u ∉ d.partners) (nv : v ∉ d.partners)
    (hq : q ∈ d.partners) (hr : r ∈ d.partners) :
    0 ≤ side p u v q * side p u v r := by
  have nz {x} (hx : x ∈ S.erase p) (hn : x ∉ d.partners) {i} (hi : i < d.m) :
      val x (cross p (d.q i)) ≠ 0 ∧ val x (cross p (d.r i)) ≠ 0 := by
    have e : val x (cross p (d.q i)) ≠ 0 := by
      intro he
      rcases ((h.central i hi).mem_iff (mem_erase.mp hx).2).mp
        (Orchard.Dual.cross_zero.mp he) with hp|hp|hp
      · exact (mem_erase.mp hx).1 hp
      · exact hn (hp.symm ▸ Run.q_mem hi)
      · exact hn (hp.symm ▸ Run.r_mem hi)
    exact ⟨e,fun he => e (Orchard.Dual.cross_zero.mpr
      (by rw [h.direction hi]; exact Orchard.Dual.cross_zero.mp he))⟩
  have a {i} (hi : i < d.m) : side p u v (d.q i) ≠ 0 :=
    mul_ne_zero (nz hu nu hi).1 (nz hv nv hi).1
  have b {i} (hi : i < d.m) : side p u v (d.r i) ≠ 0 :=
    mul_ne_zero (nz hu nu hi).2 (nz hv nv hi).2
  have first (i) (hi : i < d.m) :
      0 ≤ side p u v (d.q 0) * side p u v (d.q i) := by
    induction i with
    | zero => exact mul_self_nonneg _
    | succ i ih =>
      have hm : i < d.m := by omega
      have e := adjacent (ht i hi).1 (mem_erase.mp hu).2 (mem_erase.mp hv).2
      rw [mul_comm] at e
      exact chain (chain (ih hm) (same_column (h.central _ hm) u v) (a hm)) e (b hm)
  have all (x) (hx : x ∈ d.partners) : 0 ≤ side p u v (d.q 0)*side p u v x := by
    rcases Run.partners_cases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact first i hi
    exact chain (first i hi) (same_column (h.central _ hi) u v) (a hi)
  exact chain (by rw [mul_comm]; exact all q hq) (all r hr) (a (by have := h.five; omega))

end Direction

/-- Rows of a nonsingular homogeneous map. The affine image is only used
for points with nonzero denominator. -/
structure Rechart where
  a : Homogeneous
  b : Homogeneous
  c : Homogeneous
  nz : Homogeneous.det a b c ≠ 0

namespace Rechart
open Orchard.Dual (val cross)
variable (g : Rechart) {p q r : Point}
def D := Homogeneous.det g.a g.b g.c
def good (p : Point) := form g.c p ≠ 0
def image (p : Point) : Point := (form g.a p / form g.c p, form g.b p / form g.c p)

def swap : Rechart := ⟨g.b,g.a,g.c,by
  rw [show Homogeneous.det g.b g.a g.c = -g.D by unfold D Homogeneous.det; ring]
  exact neg_ne_zero.mpr g.nz⟩

theorem det_transform (p q r : Point) :
    Homogeneous.det ⟨form g.a p,form g.b p,form g.c p⟩
      ⟨form g.a q,form g.b q,form g.c q⟩ ⟨form g.a r,form g.b r,form g.c r⟩ =
    g.D * val r (cross p q) := by
  rw [Orchard.Dual.val_cross]
  unfold D form Homogeneous.det
  dsimp
  ring

theorem normalized (hp : g.good p) : (Homogeneous.lift (g.image p)).scale (form g.c p) =
    ⟨form g.a p,form g.b p,form g.c p⟩ := by
  simp [image,Homogeneous.lift,Homogeneous.scale,mul_div_cancel₀ _ hp]

theorem signed_area (hp : g.good p) (hq : g.good q) (hr : g.good r) :
    form g.c p * form g.c q * form g.c r * val (g.image r) (cross (g.image p) (g.image q)) =
      g.D * val r (cross p q) := by
  rw [← g.det_transform,g.normalized hp |>.symm,g.normalized hq |>.symm,g.normalized hr |>.symm,
    Homogeneous.det_scale,Homogeneous.det_lift,Orchard.Dual.val_cross]

def strip (p q : Point) := (g.image q).1 - (g.image p).1
def rise (p q : Point) := (g.image q).2 - (g.image p).2
def slope (p q : Point) := g.rise p q / g.strip p q

theorem slope_det (hp : g.good p) (hq : g.good q) (hr : g.good r)
    (nq : g.strip p q ≠ 0) (nr : g.strip p r ≠ 0) :
    g.D * val r (cross p q) =
    form g.c p * (form g.c q * g.strip p q) * (form g.c r * g.strip p r) *
      (g.slope p r - g.slope p q) := by
  rw [← g.signed_area hp hq hr,Orchard.Dual.val_cross]
  change _ * (g.strip p q * g.rise p r - g.rise p q * g.strip p r) = _
  have e : g.strip p q * g.slope p q = g.rise p q := mul_div_cancel₀ _ nq
  have h : g.strip p r * g.slope p r = g.rise p r := mul_div_cancel₀ _ nr
  rw [← e, ← h]
  ring

def Flat (p x : Point) := g.good x ∧ g.strip p x ≠ 0

theorem slope_eq (hp : g.good p) (hq : g.Flat p q) (hr : g.Flat p r) :
    g.slope p r = g.slope p q ↔ r ∈ line p q := by
  have hn : g.D ≠ 0 := g.nz
  have k := g.slope_det hp hq.1 hr.1 hq.2 hr.2
  have hd := mul_ne_zero (mul_ne_zero (show form g.c p ≠ 0 from hp)
    (mul_ne_zero hq.1 hq.2)) (mul_ne_zero hr.1 hr.2)
  rw [← Orchard.Dual.cross_zero,← sub_eq_zero,← mul_eq_zero_iff_left hd,← k,
    mul_eq_zero_iff_left hn]

def sep (x y u v : ℝ) := (u-x)*(v-x)*((u-y)*(v-y))

/-- Changing projective coordinates multiplies the four determinant test
by a positive factor. This is valid even when the cut changes. -/
theorem sign_iff {u v : Point} (hp : g.good p) (hq : g.Flat p q) (hr : g.Flat p r)
    (hu : g.Flat p u) (hv : g.Flat p v) :
    0 ≤ Direction.side p u v q * Direction.side p u v r ↔
    0 ≤ sep (g.slope p q) (g.slope p r) (g.slope p u) (g.slope p v) := by
  let w := fun t => form g.c t * g.strip p t
  have hn (t) (h : g.Flat p t) : w t ≠ 0 := mul_ne_zero h.1 h.2
  have a : 0 < g.D^4 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 g.nz)
  have b := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (show form g.c p ≠ 0 from hp) hp) (hn q hq)) (hn r hr))
    (hn u hu)) (hn v hv))
  conv => rhs; rw [← mul_nonneg_iff_of_pos_left b]
  rw [← mul_nonneg_iff_of_pos_left a]
  apply iff_of_eq
  congr 1
  unfold Direction.side
  rw [show ∀ s t x y : ℝ, g.D^4 * (s*t*(x*y)) =
      g.D*s*(g.D*t)*(g.D*x*(g.D*y)) by intros; ring,
    g.slope_det hp hq.1 hu.1 hq.2 hu.2, g.slope_det hp hq.1 hv.1 hq.2 hv.2,
    g.slope_det hp hr.1 hu.1 hr.2 hu.2, g.slope_det hp hr.1 hv.1 hr.2 hv.2]
  unfold sep w
  ring

/-- The sign of the cyclic orientation on a pencil is preserved or
reversed uniformly. The sign factor depends on the pivot and chart. -/
theorem cyclic {u : Point} (hp : g.good p) (hq : g.Flat p q) (hr : g.Flat p r)
    (hu : g.Flat p u) :
    0 < (g.slope p r - g.slope p q) * (g.slope p u - g.slope p r) *
      (g.slope p q - g.slope p u) ↔
    0 < (g.D * form g.c p)^3 * (val r (cross p q) * val u (cross p r) * val q (cross p u)) := by
  let w := fun t => form g.c t * g.strip p t
  have hn (t) (h : g.Flat p t) : w t ≠ 0 := mul_ne_zero h.1 h.2
  have h := sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero 3 (show form g.c p ≠ 0 from hp))
    (mul_ne_zero (mul_ne_zero (hn q hq) (hn r hr)) (hn u hu)))
  rw [← mul_pos_iff_of_pos_left h]
  apply iff_of_eq
  congr 1
  symm
  rw [show ∀ s t x : ℝ, (g.D * form g.c p)^3*(s*t*x) =
    form g.c p ^ 3 * (g.D*s*(g.D*t)*(g.D*x)) by intros; ring,
    g.slope_det hp hq.1 hr.1 hq.2 hr.2,g.slope_det hp hr.1 hu.1 hr.2 hu.2,
    g.slope_det hp hu.1 hq.1 hu.2 hq.2]
  unfold w
  ring

#print axioms Direction.interval
#print axioms sign_iff
#print axioms cyclic

end Rechart
end Orchard.RealRows.TheoremC
