import Orchard.Lines
import triples.orchard_smooth

/-!
# Line sections of a real cubic

Along an affine line, endpoint values and directional derivatives
determine a cubic polynomial. This treats all affine directions and
distinguishes simple, double and triple contact.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form)

variable {F : Form ℝ} {S : Finset Point} {p q r u : Point} {l : Set Point}

def along (p q : Point) (t : ℝ) : Point :=
  (p.1 + (q.1 - p.1) * t, p.2 + (q.2 - p.2) * t)

@[simp] theorem along_zero (p q : Point) : along p q 0 = p := by
  simp [along]

@[simp] theorem along_one (p q : Point) : along p q 1 = q := by
  simp [along]

theorem exists_param (hpq : p ≠ q) (hr : r ∈ line p q) :
    ∃ t : ℝ, r = along p q t := by
  rw [mem_line, Collinear] at hr
  by_cases hx : q.1 - p.1 = 0
  · have hy : q.2 - p.2 ≠ 0 :=
      fun he => hpq (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he).symm)
    rw [hx, zero_mul] at hr
    have hxr := sub_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hy)
    refine ⟨(r.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
    · simp [along, hx, hxr]
    · simp [along, mul_div_cancel₀ _ hy]
  · refine ⟨(r.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
    · simp [along, mul_div_cancel₀ _ hx]
    · dsimp only [along]
      rw [← mul_div_assoc, ← hr, mul_div_cancel_left₀ _ hx, add_sub_cancel]

def direction (F : Form ℝ) (p q : Point) : ℝ :=
  (q.1 - p.1) * F.dx p.1 p.2 + (q.2 - p.2) * F.dy p.1 p.2

theorem direction_zero (h : ¬ F.smooth p) (q : Point) : direction F p q = 0 := by
  have hx : F.dx p.1 p.2 = 0 := by_contra fun he => h (Or.inl he)
  have hy : F.dy p.1 p.2 = 0 := by_contra fun he => h (Or.inr he)
  simp [direction, hx, hy]

set_option maxHeartbeats 1600000 in
/-- Cubic Hermite interpolation along an arbitrary affine direction. -/
theorem hermite (F : Form ℝ) (p q : Point) (t : ℝ) :
    F.value (along p q t).1 (along p q t).2 =
      (1-t)^2 * ((1+2*t) * F.value p.1 p.2 + t * direction F p q) +
      t^2 * ((3-2*t) * F.value q.1 q.2 + (1-t) * direction F q p) := by
  dsimp only [along, direction, Form.value, Form.dx, Form.dy]
  ring1

theorem secant (hp : F.value p.1 p.2 = 0) (hq : F.value q.1 q.2 = 0) (t : ℝ) :
    F.value (along p q t).1 (along p q t).2 =
      t * (1-t) * ((1-t) * direction F p q + t * direction F q p) := by
  rw [hermite, hp, hq]
  ring1

theorem secant_nonzero (hl : F.noLine) (hpq : p ≠ q)
    (hp : F.value p.1 p.2 = 0) (hq : F.value q.1 q.2 = 0) :
    direction F p q ≠ 0 ∨ direction F q p ≠ 0 := by
  have hn : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_cases hx : q.1 - p.1 = 0
    · exact Or.inr fun hy => hpq
        (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    · exact Or.inl hx
  obtain ⟨t,ht⟩ := hl p.1 p.2 _ _ hn
  by_contra h
  have h₁ : direction F p q = 0 := by_contra fun he => h (Or.inl he)
  have h₂ : direction F q p = 0 := by_contra fun he => h (Or.inr he)
  apply ht
  change F.value (along p q t).1 (along p q t).2 = 0
  rw [secant hp hq t, h₁, h₂]
  ring1

/-- A cubic containing no affine line has at most one singular affine zero. -/
theorem singular_unique (hl : F.noLine) (hp : F.value p.1 p.2 = 0) (hps : ¬ F.smooth p)
    (hq : F.value q.1 q.2 = 0) (hqs : ¬ F.smooth q) : p = q := by
  by_contra hne
  exact (secant_nonzero hl hne hp hq).elim
    (fun h => h (direction_zero hps q)) (fun h => h (direction_zero hqs p))

/-- A third distinct zero gives a root of the linear factor left after
    the two known zeros have been removed. -/
theorem third_param (hpq : p ≠ q) (hp : F.value p.1 p.2 = 0)
    (hq : F.value q.1 q.2 = 0) (hr : F.value r.1 r.2 = 0) (h : r ∈ line p q)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    ∃ t : ℝ, r = along p q t ∧ t ≠ 0 ∧ 1-t ≠ 0 ∧
      (1-t) * direction F p q + t * direction F q p = 0 := by
  obtain ⟨t,rfl⟩ := exists_param hpq h
  have ht : t ≠ 0 := fun he => hrp (he ▸ along_zero p q)
  have h₁ : 1-t ≠ 0 := fun he => hrq ((sub_eq_zero.mp he) ▸ along_one p q)
  rw [secant hp hq] at hr
  exact ⟨t,rfl,ht,h₁,(mul_eq_zero.mp hr).resolve_left (mul_ne_zero ht h₁)⟩

theorem third_transverse (hl : F.noLine) (hpq : p ≠ q)
    (hp : F.value p.1 p.2 = 0) (hq : F.value q.1 q.2 = 0)
    (hr : F.value r.1 r.2 = 0) (h : r ∈ line p q) (hrp : r ≠ p) (hrq : r ≠ q) :
    direction F p q ≠ 0 := by
  obtain ⟨t,_,ht,_,he⟩ := third_param hpq hp hq hr h hrp hrq
  intro hz
  rw [hz, mul_zero, zero_add] at he
  exact (secant_nonzero hl hpq hp hq).resolve_left (not_not.mpr hz)
    ((mul_eq_zero.mp he).resolve_left ht)

theorem third_unique (hl : F.noLine) (hpq : p ≠ q)
    (hp : F.value p.1 p.2 = 0) (hq : F.value q.1 q.2 = 0)
    (hr : F.value r.1 r.2 = 0) (h : r ∈ line p q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hu : F.value u.1 u.2 = 0) (h' : u ∈ line p q) (hup : u ≠ p) (huq : u ≠ q) :
    r = u := by
  have hd := third_transverse hl hpq hp hq hr h hrp hrq
  obtain ⟨t,et,_,_,ht⟩ := third_param hpq hp hq hr h hrp hrq
  obtain ⟨s,es,_,_,hs⟩ := third_param hpq hp hq hu h' hup huq
  have he : t = s := by
    apply mul_right_cancel₀ hd
    linear_combination t * hs - s * ht
  rw [et, es, he]

/-- At a zero with a nonzero gradient, the tangent is a genuine line. -/
def tangent (F : Form ℝ) (p : Point) : Set Point :=
  linearLine (F.dx p.1 p.2) (F.dy p.1 p.2)
    (F.dx p.1 p.2 * p.1 + F.dy p.1 p.2 * p.2)

theorem tangent_isLine (h : F.smooth p) : IsLine (tangent F p) :=
  isLine_iff_linear.mpr ⟨_,_,_,h,rfl⟩

@[simp] theorem mem_tangent : q ∈ tangent F p ↔ direction F p q = 0 := by
  rw [tangent, mem_linearLine, ← sub_eq_zero]
  rw [show direction F p q = F.dx p.1 p.2 * q.1 + F.dy p.1 p.2 * q.2 -
      (F.dx p.1 p.2 * p.1 + F.dy p.1 p.2 * p.2) by unfold direction; ring1]

@[simp] theorem tangent_self (F : Form ℝ) (p : Point) : p ∈ tangent F p := by
  simp [direction]

theorem tangent_eq_line (hs : F.smooth p) (hpq : p ≠ q) :
    tangent F p = line p q ↔ direction F p q = 0 := by
  rw [← mem_tangent]
  exact ⟨fun he => he.symm ▸ right_mem_line p q,
    fun h => line_unique (tangent_isLine hs) (tangent_self F p) h hpq⟩

/-- Singular points make the directional derivative vanish on every
    line. In that case the formal gradient equation is the whole plane. -/
theorem singular_tangent (h : ¬ F.smooth p) : tangent F p = Set.univ := by
  ext q
  simp [direction_zero h]

/-- A finite set of zeros of a cubic without a line component. -/
def zeroSet (S : Finset Point) (F : Form ℝ) : Finset Point :=
  S.filter fun p => F.value p.1 p.2 = 0

@[simp] theorem mem_zeroSet : p ∈ zeroSet S F ↔ p ∈ S ∧ F.value p.1 p.2 = 0 :=
  Finset.mem_filter

theorem line_bound (hf : F.noLine) (hl : IsLine l) :
    (pointsOn (zeroSet S F) l).card ≤ 3 := by
  let Z := pointsOn (zeroSet S F) l
  by_cases h : 1 < Z.card
  · obtain ⟨p,hp,q,hq,hn⟩ := Finset.one_lt_card.mp h
    obtain ⟨⟨_,hp'⟩,hpl⟩ := (by simpa only [Z, mem_pointsOn, mem_zeroSet] using hp :
      (p ∈ S ∧ F.value p.1 p.2 = 0) ∧ p ∈ l)
    obtain ⟨⟨_,hq'⟩,hql⟩ := (by simpa only [Z, mem_pointsOn, mem_zeroSet] using hq :
      (q ∈ S ∧ F.value q.1 q.2 = 0) ∧ q ∈ l)
    have he := line_unique hl hpl hql hn
    have hb : ((Z.erase p).erase q).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro r u hr hu
      simp only [Finset.mem_erase, Z, mem_pointsOn, mem_zeroSet, he] at hr hu
      exact third_unique hf hn hp' hq' hr.2.2.1.2 hr.2.2.2 hr.2.1 hr.1
        hu.2.2.1.2 hu.2.2.2 hu.2.1 hu.1
    have hc := Finset.card_erase_add_one hp
    have hc' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hn.symm,hq⟩)
    change Z.card ≤ 3
    omega
  · change Z.card ≤ 3
    omega

/-- Every point of a three-point line on a line-free cubic is smooth,
    and the line is transverse there. -/
theorem three_transverse (hf : F.noLine) (hl : IsLine l)
    (h : 3 ≤ (pointsOn (zeroSet S F) l).card) (hp : p ∈ pointsOn (zeroSet S F) l) :
    F.smooth p ∧ l ≠ tangent F p := by
  have hc := Finset.card_erase_add_one hp
  obtain ⟨q,hq,r,hr,hqr⟩ := Finset.one_lt_card.mp (show 1 <
    ((pointsOn (zeroSet S F) l).erase p).card by omega)
  simp only [Finset.mem_erase, mem_pointsOn, mem_zeroSet] at hp hq hr
  have he := line_unique hl hp.2 hq.2.2 hq.1.symm
  have hd := third_transverse hf hq.1.symm hp.1.2 hq.2.1.2 hr.2.1.2
    (he ▸ hr.2.2) hr.1 hqr.symm
  exact ⟨by_contra fun hn => hd (direction_zero hn q),
    fun ht => hd (mem_tangent.mp (ht ▸ hq.2.2))⟩

/-- The restriction is a polynomial in the affine parameter. -/
def restriction (F : Form ℝ) (p q : Point) (t : ℝ) : ℝ :=
  F.value (along p q t).1 (along p q t).2

def secondCoeff (F : Form ℝ) (p q : Point) : ℝ :=
  3 * (F.value q.1 q.2 - F.value p.1 p.2) - 2 * direction F p q + direction F q p

def thirdCoeff (F : Form ℝ) (p q : Point) : ℝ :=
  2 * (F.value p.1 p.2 - F.value q.1 q.2) + direction F p q - direction F q p

theorem restriction_eq (F : Form ℝ) (p q : Point) (t : ℝ) :
    restriction F p q t =
      ((thirdCoeff F p q * t + secondCoeff F p q) * t + direction F p q) * t +
        F.value p.1 p.2 := by
  rw [restriction, hermite, thirdCoeff, secondCoeff]
  ring1

theorem restriction_deg (F : Form ℝ) (p q : Point) :
    OrchardPlane.Deg 3 (restriction F p q) := by
  rw [show restriction F p q = _ from funext (restriction_eq F p q)]
  exact OrchardPlane.cubic_poly _ _ _ _

theorem restriction_nonzero (hl : F.noLine) (hpq : p ≠ q) :
    ∃ t, restriction F p q t ≠ 0 := by
  apply hl p.1 p.2 (q.1-p.1) (q.2-p.2)
  by_cases hx : q.1 - p.1 = 0
  · exact Or.inr fun hy => hpq
      (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
  · exact Or.inl hx

/-- The existing polynomial-function definition of a double root
    agrees with the gradient criterion, including at singular zeros. -/
theorem double_iff :
    OrchardPlane.Double 0 (restriction F p q) ↔ F.value p.1 p.2 = 0 ∧ direction F p q = 0 := by
  let k := fun t : ℝ => (thirdCoeff F p q * t + secondCoeff F p q) * t + direction F p q
  have hk : OrchardPlane.Poly k := (OrchardPlane.quadratic_poly _ _ _).poly
  have he (h : F.value p.1 p.2 = 0) (t : ℝ) : restriction F p q t = (t-0)*k t := by
    rw [restriction_eq, h]
    dsimp only [k]
    ring1
  constructor
  · intro h
    have hz : F.value p.1 p.2 = 0 := by simpa only [restriction, along_zero] using h.at_root
    obtain ⟨g,hg,hg₀,he'⟩ := h
    have hu := OrchardPlane.unique_off OrchardPlane.many_ordered (hk.sub hg) 0 (by
      intro t ht
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
      exact (he hz t).symm.trans (he' t)) 0
    exact ⟨hz,by simpa only [k, hg₀, mul_zero, zero_add, sub_zero] using hu⟩
  · rintro ⟨hz,hd⟩
    exact ⟨k,hk,by simp [k,hd],he hz⟩

theorem tangent_double (hs : F.smooth p) (hp : F.value p.1 p.2 = 0) (hpq : p ≠ q) :
    OrchardPlane.Double 0 (restriction F p q) ↔ tangent F p = line p q := by
  rw [double_iff, tangent_eq_line hs hpq, and_iff_right hp]

/-- Exact order of vanishing at parameter zero. The remaining factor
    is a polynomial and has nonzero constant term. -/
def OrderAtZero (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ g, OrchardPlane.Poly g ∧ g 0 ≠ 0 ∧ ∀ t : ℝ, f t = t^n * g t

variable {f : ℝ → ℝ} {m n : ℕ}

private theorem OrderAtZero.not_lt (ha : OrderAtZero f m) (hb : OrderAtZero f n) :
    ¬ m < n := by
  intro h
  obtain ⟨u,hu,h₀,he⟩ := ha
  obtain ⟨v,hv,_,he'⟩ := hb
  have hp : OrchardPlane.Poly (fun t : ℝ => t^(n-m)) := (OrchardPlane.Deg.pow _).poly
  have hh := OrchardPlane.unique_off OrchardPlane.many_ordered (hu.sub (hp.mul hv)) 0 (by
    intro t ht
    apply sub_eq_zero.mpr
    apply mul_left_cancel₀ (pow_ne_zero m ht)
    rw [← he, he', ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]) 0
  apply h₀
  simpa only [zero_pow (show n-m ≠ 0 by omega), zero_mul, sub_zero] using hh

theorem OrderAtZero.unique (ha : OrderAtZero f m) (hb : OrderAtZero f n) : m = n :=
  le_antisymm (le_of_not_gt (hb.not_lt ha)) (le_of_not_gt (ha.not_lt hb))

/-- This elementary substitution keeps the same degree bound under
    a change of affine parameter. -/
private theorem scale_input (h : OrchardPlane.Deg n f) (s : ℝ) :
    OrchardPlane.Deg n (fun t => f (s*t)) := by
  induction n generalizing f with
  | zero => exact fun x y => h (s*x) (s*y)
  | succ n ih =>
    intro a
    obtain ⟨g,hg,he⟩ := h (s*a)
    refine ⟨_,(ih hg).scale s,?_⟩
    intro t
    rw [he]
    ring1

theorem OrderAtZero.scale (h : OrderAtZero f n) {s : ℝ} (hs : s ≠ 0) :
    OrderAtZero (fun t => f (s*t)) n := by
  obtain ⟨g,⟨k,hg⟩,hn,he⟩ := h
  refine ⟨_,((scale_input hg s).scale (s^n)).poly,?_,?_⟩
  · rw [mul_zero]
    exact mul_ne_zero (pow_ne_zero _ hs) hn
  · intro t
    change f (s*t) = t^n * (s^n * g (s*t))
    rw [he, mul_pow]
    ring1

theorem order_change (h : OrderAtZero (restriction F p q) n) (hpq : p ≠ q)
    (hr : r ∈ line p q) (hrp : r ≠ p) :
    OrderAtZero (restriction F p r) n := by
  obtain ⟨s,rfl⟩ := exists_param hpq hr
  have hs : s ≠ 0 := fun hz => hrp (hz ▸ along_zero p q)
  have he : restriction F p (along p q s) = fun t => restriction F p q (s*t) := by
    funext t
    have ha : along p (along p q s) t = along p q (s*t) := by
      apply Prod.ext <;> dsimp only [along] <;> ring1
    rw [restriction, restriction, ha]
  rw [he]
  exact h.scale hs

/-- For a proper direction the order is one, two, or three. A zero
    gradient rules out the first case in every direction. -/
theorem contact_cases (hl : F.noLine) (hpq : p ≠ q) (hp : F.value p.1 p.2 = 0) :
    (direction F p q ≠ 0 ∧ OrderAtZero (restriction F p q) 1) ∨
    (direction F p q = 0 ∧ secondCoeff F p q ≠ 0 ∧ OrderAtZero (restriction F p q) 2) ∨
    (direction F p q = 0 ∧ secondCoeff F p q = 0 ∧ thirdCoeff F p q ≠ 0 ∧
      OrderAtZero (restriction F p q) 3) := by
  by_cases hd : direction F p q = 0
  · by_cases h₂ : secondCoeff F p q = 0
    · have h₃ : thirdCoeff F p q ≠ 0 := by
        intro he
        obtain ⟨t,ht⟩ := restriction_nonzero hl hpq
        apply ht
        simp [restriction_eq, he, h₂, hd, hp]
      refine Or.inr (Or.inr ⟨hd,h₂,h₃,_,(OrchardPlane.Deg.const 0 _).poly,h₃,?_⟩)
      intro t
      rw [restriction_eq, hp, hd, h₂]
      ring1
    · refine Or.inr (Or.inl ⟨hd,h₂,_,
        (OrchardPlane.linear_poly (thirdCoeff F p q) (secondCoeff F p q)).poly,?_,?_⟩)
      · simpa only [mul_zero, zero_add] using h₂
      · intro t
        rw [restriction_eq, hp, hd]
        ring1
  · refine Or.inl ⟨hd,_,(OrchardPlane.quadratic_poly (thirdCoeff F p q)
      (secondCoeff F p q) (direction F p q)).poly,?_,?_⟩
    · simpa only [mul_zero, zero_add] using hd
    · intro t
      rw [restriction_eq, hp]
      ring1

theorem tangent_order (hl : F.noLine) (hpq : p ≠ q) (hp : F.value p.1 p.2 = 0)
    (ht : direction F p q = 0) :
    OrderAtZero (restriction F p q) 2 ∨ OrderAtZero (restriction F p q) 3 := by
  rcases contact_cases hl hpq hp with ⟨hd,_⟩ | ⟨_,_,h₂⟩ | ⟨_,_,_,h₃⟩
  · exact False.elim (hd ht)
  · exact Or.inl h₂
  · exact Or.inr h₃

theorem singular_order (hl : F.noLine) (hpq : p ≠ q) (hp : F.value p.1 p.2 = 0)
    (hs : ¬ F.smooth p) :
    OrderAtZero (restriction F p q) 2 ∨ OrderAtZero (restriction F p q) 3 :=
  tangent_order hl hpq hp (direction_zero hs q)

theorem along_mem_line (p q : Point) (t : ℝ) : along p q t ∈ line p q := by
  rw [mem_line, Collinear]
  dsimp only [along]
  ring1

theorem along_ne (hpq : p ≠ q) {t : ℝ} (ht : t ≠ 0) : along p q t ≠ p := by
  intro he
  have hx : (q.1 - p.1) * t = 0 := add_left_cancel
    ((congrArg Prod.fst he).trans (add_zero p.1).symm)
  have hy : (q.2 - p.2) * t = 0 := add_left_cancel
    ((congrArg Prod.snd he).trans (add_zero p.2).symm)
  exact hpq (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right ht)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right ht)).symm)

/-- On a double-root direction a second *affine* zero exists precisely
    when both higher coefficients are nonzero. A drop of degree in
    the restriction is allowed, even for a full cubic. -/
theorem residual_iff (hl : F.noLine) (hpq : p ≠ q) (hp : F.value p.1 p.2 = 0)
    (ht : direction F p q = 0) :
    (∃ r ∈ line p q, r ≠ p ∧ F.value r.1 r.2 = 0) ↔
      secondCoeff F p q ≠ 0 ∧ thirdCoeff F p q ≠ 0 := by
  have he (t : ℝ) : restriction F p q t =
      (thirdCoeff F p q * t + secondCoeff F p q) * (t*t) := by
    rw [restriction_eq, hp, ht]
    ring1
  constructor
  · rintro ⟨r,hm,hn,hz⟩
    obtain ⟨t,rfl⟩ := exists_param hpq hm
    have ht' : t ≠ 0 := fun h => hn (h ▸ along_zero p q)
    change restriction F p q t = 0 at hz
    rw [he] at hz
    have hy := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero ht' ht')
    have h₃ : thirdCoeff F p q ≠ 0 := by
      intro e
      obtain ⟨s,hs⟩ := restriction_nonzero hl hpq
      apply hs
      rw [he,e,zero_mul,zero_add]
      simpa [e] using congrArg (· * (s*s)) hy
    refine ⟨fun e => ?_,h₃⟩
    rw [e,add_zero] at hy
    exact mul_ne_zero h₃ ht' hy
  · rintro ⟨h₂,h₃⟩
    let t := -secondCoeff F p q / thirdCoeff F p q
    have ht' : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₂) h₃
    refine ⟨along p q t,along_mem_line _ _ _,along_ne hpq ht',?_⟩
    change restriction F p q t = 0
    rw [he, show thirdCoeff F p q * t = -secondCoeff F p q from mul_div_cancel₀ _ h₃,
      neg_add_cancel, zero_mul]

/-- A tangent direction containing another affine zero has exact order
    two at the first point and order one at the other. -/
theorem tangent_pair (hl : F.noLine) (hpq : p ≠ q)
    (hp : F.value p.1 p.2 = 0) (hq : F.value q.1 q.2 = 0)
    (ht : direction F p q = 0) :
    OrderAtZero (restriction F p q) 2 ∧
    OrderAtZero (restriction F q p) 1 ∧ F.smooth q := by
  have h₂ := ((residual_iff hl hpq hp ht).mp ⟨q,right_mem_line p q,hpq.symm,hq⟩).1
  have hq' := (secant_nonzero hl hpq hp hq).resolve_left (not_not.mpr ht)
  refine ⟨?_,?_,by_contra fun he => hq' (direction_zero he p)⟩
  · rcases contact_cases hl hpq hp with ⟨h,_⟩ | ⟨_,_,h⟩ | ⟨_,h,_,_⟩
    · exact False.elim (h ht)
    · exact h
    · exact False.elim (h₂ h)
  · rcases contact_cases hl hpq.symm hq with ⟨_,h⟩ | ⟨h,_,_⟩ | ⟨h,_,_,_⟩
    · exact h
    · exact False.elim (hq' h)
    · exact False.elim (hq' h)

end Orchard.RealRows

#print axioms Orchard.RealRows.hermite
#print axioms Orchard.RealRows.singular_unique
#print axioms Orchard.RealRows.line_bound
#print axioms Orchard.RealRows.three_transverse
#print axioms Orchard.RealRows.tangent_double
#print axioms Orchard.RealRows.OrderAtZero.unique
#print axioms Orchard.RealRows.order_change
#print axioms Orchard.RealRows.contact_cases
#print axioms Orchard.RealRows.singular_order
#print axioms Orchard.RealRows.residual_iff
#print axioms Orchard.RealRows.tangent_pair
