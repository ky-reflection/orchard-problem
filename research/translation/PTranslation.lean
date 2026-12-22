import research.translation.GTransform

/-! Local translation and canonical step in a common chart. No lattice
exclusion or global pencil hypothesis is used here. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace Rechart
variable {S : Finset Point} {g : Rechart} {d : Run} {p q r : Point}

theorem regular_col (h : Regular S p q r) (hp : g.good p) (hq : g.good q) (hr : g.good r) :
    Collinear (g.image p) (g.image q) (g.image r) := by
  have e := g.signed_area hp hq hr
  rw [Orchard.Dual.cross_zero.mpr h.col,mul_zero] at e
  exact Orchard.Dual.cross_zero.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero hp hq) hr))

/-- In the chosen chart the three axes are vertical and distinct.
There is no need for points outside the witnesses to be finite. -/
structure Upright (S : Finset Point) (g : Rechart) (p : Point) (d : Run)
    (b c : ℝ) : Prop where
  valid : d.Valid S p
  traced : d.Traced S p
  pivot : g.good p
  off : g.good d.u ∧ (g.image d.u).1 = (g.image p).1
  first : ∀ i, i < d.m → g.good (d.q i) ∧ (g.image (d.q i)).1 = b
  second : ∀ i, i < d.m → g.good (d.r i) ∧ (g.image (d.r i)).1 = c
  ab : b ≠ (g.image p).1
  ac : c ≠ (g.image p).1
  bc : b ≠ c

def Y (g : Rechart) (q : Point) := (g.image q).2

variable {b c : ℝ}

namespace Upright
variable (h : Upright S g p d b c)
include h

/-- The composite of the two central projections has this same increment
for every input ordinate, including ordinates outside the observed strip. -/
theorem projection (z t y : ℝ)
    (h1 : Collinear (g.image p) (b,z) (c,t))
    (h2 : Collinear (g.image d.u) (b,y) (c,t)) :
    (c-(g.image p).1)*(y-z) = (c-b)*(g.Y d.u - g.Y p) := by
  simp only [Collinear,h.off.2] at h1 h2
  unfold Y
  linear_combination h1-h2

theorem increment :
    ∃ s : ℝ, s ≠ 0 ∧ (c-(g.image p).1)*s = (c-b)*(g.Y d.u-g.Y p) ∧
      ∀ i, i+1 < d.m → g.Y (d.q (i+1)) = g.Y (d.q i) + s := by
  have eq (i) (hi : i+1 < d.m) :
      (c-(g.image p).1)*(g.Y (d.q (i+1))-g.Y (d.q i)) = (c-b)*(g.Y d.u-g.Y p) := by
    have hi' : i < d.m := by omega
    obtain ⟨hq,eq⟩ := h.first i hi'
    obtain ⟨hq',eq'⟩ := h.first _ hi
    obtain ⟨hr,er⟩ := h.second i hi'
    apply h.projection _ (g.Y (d.r i)) _
    · simpa only [← eq,← er,Y,Prod.mk.eta] using regular_col (h.valid.central i hi') h.pivot hq hr
    · simpa only [← eq',← er,Y,Prod.mk.eta] using regular_col (h.valid.plus i hi) h.off.1 hq' hr
  have hm := h.valid.five
  have e0 := eq 0 (by omega)
  refine ⟨_,?_,e0,?_⟩
  · have ha := h.first 0 (by omega)
    have hb := h.first 1 (by omega)
    intro e
    exact h.valid.q_ne (show 1 < d.m by omega) (show 0 < d.m by omega) (by decide)
      (g.image_inj hb.1 ha.1 (Prod.ext (hb.2.trans ha.2.symm) (sub_eq_zero.mp e)))
  · intro i hi
    have he := mul_left_cancel₀ (sub_ne_zero.mpr h.ac) ((eq i hi).trans e0.symm)
    linarith

private theorem flat {x : Point} (hx : g.good x) (e : (g.image x).1 = b) : g.Flat p x :=
  ⟨hx,sub_ne_zero.mpr (e ▸ h.ab)⟩

/-- Empty-arc test expressed on the complete finite part of the axis.
The four factors remove both denominator signs and the direction cut. -/
theorem separated (i) (hi : i+1 < d.m) {x y : Point}
    (hx : x ∈ S) (hy : y ∈ S) (gx : g.good x) (gy : g.good y)
    (ex : (g.image x).1 = b) (ey : (g.image y).1 = b) :
    0 ≤ (g.Y x - g.Y (d.q i)) * (g.Y x - g.Y (d.q (i+1))) *
        ((g.Y y - g.Y (d.q i)) * (g.Y y - g.Y (d.q (i+1)))) := by
  obtain ⟨hq,eq⟩ := h.first i (by omega)
  obtain ⟨hq',eq'⟩ := h.first _ hi
  obtain ⟨hr,er⟩ := h.second _ hi
  have rflat : g.Flat p (d.r (i+1)) := ⟨hr,sub_ne_zero.mpr (er ▸ h.ac)⟩
  have e := (g.sign_iff h.pivot (h.flat hq eq) rflat (h.flat gx ex) (h.flat gy ey)).mp
    (Direction.adjacent (h.traced i hi).2 hx hy)
  have hh := (g.slope_eq h.pivot (h.flat hq' eq') rflat).mpr (h.valid.central _ hi).col
  rw [hh] at e
  let k := b-(g.image p).1
  have mul (z : Point) (he : (g.image z).1 = b) :
      k * g.slope p z = g.Y z-g.Y p := by
    unfold slope strip rise Y
    rw [he]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.ab)
  have diff (z u) (hz : (g.image z).1 = b) (hu : (g.image u).1 = b) :
      g.Y z-g.Y u = k*(g.slope p z-g.slope p u) := by
    rw [mul_sub,mul z hz,mul u hu]
    ring
  rw [diff _ _ ex eq,diff _ _ ex eq',diff _ _ ey eq,diff _ _ ey eq']
  convert mul_nonneg (sq_nonneg (k^2)) e using 1
  unfold sep
  ring

theorem consecutive {s : ℝ} (step : s ≠ 0)
    (inc : ∀ i, i+1 < d.m → g.Y (d.q (i+1)) = g.Y (d.q i) + s)
    (i) (hi : i+1 < d.m) {x : Point} (hx : x ∈ S) (gx : g.good x) (ex : (g.image x).1 = b) :
    0 ≤ (g.Y x-g.Y (d.q i))*(g.Y x-g.Y (d.q (i+1))) := by
  have hm := h.valid.five
  have aux : ∃ j < d.m, 0 < (g.Y (d.q j)-g.Y (d.q i))*(g.Y (d.q j)-g.Y (d.q (i+1))) := by
    by_cases e : i = 0
    · subst i
      refine ⟨2,by omega,?_⟩
      rw [show 2 = 1+1 by rfl,inc 1 (by omega),inc 0 (by omega)]
      nlinarith [sq_pos_of_ne_zero step]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    refine ⟨j,by omega,?_⟩
    rw [inc _ hi,inc j (by omega)]
    nlinarith [sq_pos_of_ne_zero step]
  obtain ⟨j,hj,pos⟩ := aux
  exact nonneg_of_mul_nonneg_left
    (h.separated i hi hx (h.valid.central _ hj).q_mem gx (h.first _ hj).1 ex (h.first _ hj).2) pos

end Upright

/-- Distances are taken in *one fixed chart*, over the complete original
axis, including points later discarded from the triple system. -/
def neighbour (S : Finset Point) (g : Rechart) (x y : Point) :=
  y ∈ S ∧ g.good y ∧ (g.image y).1 = (g.image x).1 ∧ g.Y y ≠ g.Y x

def LeastStep (S : Finset Point) (g : Rechart) (x : Point) (s : ℝ) :=
  (∃ y, neighbour S g x y ∧ s = |g.Y y-g.Y x|) ∧
    ∀ y, neighbour S g x y → s ≤ |g.Y y-g.Y x|

def step (S : Finset Point) (g : Rechart) (x : Point) :=
  if h : ∃ s, LeastStep S g x s then h.choose else 1

theorem step_pos (S : Finset Point) (g : Rechart) (x : Point) : 0 < step S g x := by
  unfold step
  split
  · rename_i h
    obtain ⟨y,hy,e⟩ := h.choose_spec.1
    rw [e]
    exact abs_pos.mpr (sub_ne_zero.mpr hy.2.2.2)
  exact one_pos

theorem least_eq {s : ℝ} (h : LeastStep S g p s) : step S g p = s := by
  have ex : ∃ t, LeastStep S g p t := ⟨s,h⟩
  rw [step,dite_eq_left ex]
  obtain ⟨y,hy,ey⟩ := h.1
  obtain ⟨z,hz,ez⟩ := ex.choose_spec.1
  exact le_antisymm ((ex.choose_spec.2 _ hy).trans_eq ey.symm) ((h.2 _ hz).trans_eq ez.symm)

private theorem outside {u x y z : ℝ} (nz : u ≠ y) (e : z-y = y-x)
    (l : 0 ≤ (u-x)*(u-y)) (r : 0 ≤ (u-y)*(u-z)) : |z-y| ≤ |u-y| := by
  rw [abs_le]
  rcases nz.lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    have a : u ≤ x := le_of_not_gt fun k =>
      (mul_neg_of_pos_of_neg (sub_pos.mpr k) (sub_neg.mpr h)).not_ge l
    have d : u ≤ z := le_of_not_gt fun k =>
      (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr k)).not_ge r
    constructor <;> linarith
  rw [abs_of_pos (sub_pos.mpr h)]
  have a : x ≤ u := le_of_not_gt fun k =>
    (mul_neg_of_neg_of_pos (sub_neg.mpr k) (sub_pos.mpr h)).not_ge l
  have d : z ≤ u := le_of_not_gt fun k =>
    (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr k)).not_ge r
  constructor <;> linarith

theorem Upright.canonical (h : Upright S g p d b c) (i : ℕ) (hi : 0 < i) (hj : i+1 < d.m) :
    step S g (d.q i) = |g.Y (d.q (i+1)) - g.Y (d.q i)| := by
  obtain ⟨s,ns,_,inc⟩ := h.increment
  have nxt := inc i hj
  have prev := inc (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at prev
  have he := h.first i (by omega)
  have hf := h.first _ hj
  apply least_eq
  refine ⟨⟨d.q (i+1),⟨(h.valid.central _ hj).q_mem,hf.1,hf.2.trans he.2.symm,?_⟩,rfl⟩,?_⟩
  · intro eq
    exact ns (by linarith)
  rintro x ⟨hx,hg,e,n⟩
  have l := h.consecutive ns inc (i-1) (by omega) hx hg (e.trans he.2)
  rw [Nat.sub_add_cancel hi] at l
  exact outside n (by linarith) l (h.consecutive ns inc i hj hx hg (e.trans he.2))

/-- A compatible triple has the shift required by Vertical, using the
same total step function for *all* witnesses in this chart. -/
theorem shift (h : Upright S g p d b c) (h' : Upright S g p d.flip c b)
    (i : ℕ) (hi : 0 < i) (hj : i+1 < d.m) :
    shifted (g.image p) (g.image (d.q i)) (g.image (d.r i))
      (step S g (d.q i)) (step S g (d.r i)) := by
  refine ⟨_,_,(h.canonical i hi hj).symm,(h'.canonical i hi hj).symm,?_⟩
  have eq := (h.first i (by omega)).2.trans (h.first _ hj).2.symm
  have er := (h.second i (by omega)).2.trans (h.second _ hj).2.symm
  simp only [Run.flip,Y,add_sub_cancel,eq,er,Prod.mk.eta]
  exact regular_col (h.valid.central _ hj) h.pivot (h.first _ hj).1 (h.second _ hj).1

#print axioms Upright.increment
#print axioms Upright.consecutive
#print axioms Upright.canonical
#print axioms shift

end Rechart
end Orchard.RealRows.TheoremC
