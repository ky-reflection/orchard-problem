import Std

/- Shared integer argument for the paired covers.
   Prices are in hundredths. Scalar interval endpoints are in thousandths.
   Each profile contains the vertices that can contribute at the active prices. -/
namespace OrchardRange
set_option maxHeartbeats 64000000
set_option maxRecDepth 45000

structure Band where
  ref : Int
  last : Int
  firstA : Int
  lastA : Int
  mode : Int
  top : Int
  l : Int
  r : Int
  price : Int
  reserve : Int

structure Profile where
  a : Int
  grid : Int
  hull : List (Int × Int)

def factor (b : Band) : Int := if b.firstA = 0 then 1 else b.firstA*(b.firstA-9)
-- Width j and remaining part j' give the actual coefficient 9 j'/j.
def width (b : Band) : Int := max 1 b.firstA
def part (b : Band) : Int := max 1 (b.firstA-9)
def arg (b : Band) (t : Int) : Int :=
  if b.firstA = 0 then t else (t-9000)*b.firstA

def xval (b : Band) (a : Profile) : Int := arg b (1000*a.a)

-- 250000 times the required sum after reserving at most one curve.
def need (b : Band) (n : Int) : Int :=
  250000*(n*n-45*n+266-b.reserve) - 1250*b.price*(19*n-142)

def deriv (b : Band) : Int := 500000*b.ref - 11250000 - 23750*b.price

-- 250000 times the positive part of the profile excess.
def pay (b : Band) (a : Profile) : Int :=
  2500*a.hull.foldl (fun m y => max m (100*y.2-b.price*y.1)) 0

def ratio (b : Band) (a : Profile) : Int :=
  width b*(a.a-9)*pay b a

def valley (q u x e l r : Int) : Bool :=
  if q*x ≤ (q+u)*l then decide (0 < q*(x-l)^2-u*(e-l*l))
  else if (q+u)*r ≤ q*x then decide (0 < q*(x-r)^2-u*(e-r*r))
  else decide (e*(q+u) < q*x*x)

def valid (b : Band) (a : Profile) : Bool :=
  if b.top < a.a then true
  else
    let u := ratio b a
    let x := xval b a
    let q := 9*part b*need b b.ref
    let s := 9*part b*deriv b
    let r := arg b b.r
    if u ≤ 0 then true
    else decide (0 < q ∧ 0 < s ∧ r < x ∧ 9000000*factor b*u ≤ s*(x-r)^2)
          && valley q u x (9000000*factor b*(b.ref-b.firstA)) (arg b b.l) r

private theorem sq0 (x : Int) : 0 ≤ x*x := by
  by_cases h : x ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem above (q u x e l r c z : Int) (hq : 0 < q) (hu : 0 < u)
    (hc : 0 < c) (hl : l*c ≤ z) (hr : z ≤ r*c)
    (test : valley q u x e l r = true) :
    0 < q*(x*c-z)^2-u*(e*(c*c)-z*z) := by
  have hcc := Int.mul_pos hc hc
  have hadd : 0 < q+u := by omega
  unfold valley at test
  split at test
  · rename_i side
    have ht := Int.mul_pos (of_decide_eq_true test) hcc
    have h₁ := Int.mul_nonneg (show 0 ≤ z-l*c by omega) (show 0 ≤ z-l*c by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ (q+u)*l-q*x by omega) (Int.le_of_lt hc)
    have h₃ := Int.mul_nonneg (show 0 ≤ z-l*c by omega) h₂
    have h₄ := Int.mul_nonneg (Int.le_of_lt hadd) h₁
    have eq : q*(x*c-z)^2-u*(e*(c*c)-z*z) =
        (q*(x-l)^2-u*(e-l*l))*(c*c) + (q+u)*((z-l*c)*(z-l*c)) +
        2*((z-l*c)*(((q+u)*l-q*x)*c)) := by grind
    omega
  split at test
  · rename_i side
    have ht := Int.mul_pos (of_decide_eq_true test) hcc
    have h₁ := Int.mul_nonneg (show 0 ≤ r*c-z by omega) (show 0 ≤ r*c-z by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ q*x-(q+u)*r by omega) (Int.le_of_lt hc)
    have h₃ := Int.mul_nonneg (show 0 ≤ r*c-z by omega) h₂
    have h₄ := Int.mul_nonneg (Int.le_of_lt hadd) h₁
    have eq : q*(x*c-z)^2-u*(e*(c*c)-z*z) =
        (q*(x-r)^2-u*(e-r*r))*(c*c) + (q+u)*((r*c-z)*(r*c-z)) +
        2*((r*c-z)*((q*x-(q+u)*r)*c)) := by grind
    omega
  have hv := of_decide_eq_true test
  have hp := Int.mul_pos (Int.mul_pos hu (show 0 < q*x*x-e*(q+u) by omega)) hcc
  have hs := sq0 ((q+u)*z-q*x*c)
  have eq : (q+u)*(q*(x*c-z)^2-u*(e*(c*c)-z*z)) =
      ((q+u)*z-q*x*c)*((q+u)*z-q*x*c) + u*(q*x*x-e*(q+u))*(c*c) := by grind
  apply Classical.byContradiction
  intro hh
  have h := Int.le_of_not_gt hh
  have := Int.mul_nonneg (Int.le_of_lt hadd)
    (show 0 ≤ -(q*(x*c-z)^2-u*(e*(c*c)-z*z)) by omega)
  rw [Int.mul_neg] at this
  omega



def poly (b : Band) (n : Int) (a : Profile) (z c : Int) : Int :=
  9*part b*need b n*(xval b a*c-z)^2 -
    ratio b a*((9000000*factor b*(n-b.firstA))*(c*c)-z*z)

private theorem extend (b : Band) (n : Int) (a : Profile) (z c : Int) (hn : b.ref ≤ n)
    (hc : 0 < c) (hr : z ≤ arg b b.r*c)
    (hs : 0 < 9*part b*deriv b) (hx : arg b b.r < xval b a)
    (hslope : 9000000*factor b*ratio b a ≤ 9*part b*deriv b*(xval b a-arg b b.r)^2)
    (h0 : 0 < poly b b.ref a z c) : 0 < poly b n a z c := by
  let s := 9*part b*deriv b
  let x := xval b a
  let r := arg b b.r
  let f := 9000000*factor b*ratio b a
  change f ≤ s*(x-r)^2 at hslope
  change 0 < s at hs
  change r < x at hx
  change z ≤ r*c at hr
  have h₁ := Int.mul_nonneg (show 0 ≤ s*(x-r)^2-f by omega)
    (Int.le_of_lt (Int.mul_pos hc hc))
  have h₂ := Int.mul_pos (show 0 < x-r by omega) hc
  have hx' : (x-r)*c = x*c-r*c := by grind
  have h₃ := Int.mul_nonneg (show 0 ≤ r*c-z by omega)
    (show 0 ≤ x*c-z+(x-r)*c by omega)
  have h₄ := Int.mul_nonneg (Int.le_of_lt hs) h₃
  have id : s*(x*c-z)^2-f*(c*c) =
      (s*(x-r)^2-f)*(c*c) + s*((r*c-z)*(x*c-z+(x-r)*c)) := by grind
  have h₅ := Int.mul_nonneg (show 0 ≤ n-b.ref by omega)
    (show 0 ≤ s*(x*c-z)^2-f*(c*c) by omega)
  have hpart : 0 < part b := by unfold part; omega
  have h₆ := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (show (0:Int)<2250000 by omega) hpart))
    (sq0 ((n-b.ref)*(x*c-z)))
  have growth : poly b n a z c = poly b b.ref a z c +
      (n-b.ref)*(s*(x*c-z)^2-f*(c*c)) +
      2250000*part b*(((n-b.ref)*(x*c-z))*((n-b.ref)*(x*c-z))) := by
    unfold poly s f x need deriv
    grind
  omega



def Base (b : Band) : Prop :=
  0 < need b b.ref ∧ 0 < deriv b ∧ (b.firstA = 0 ∨ 9 < b.firstA)

def Certified (ps : List Profile) (b : Band) : Prop :=
  Base b ∧ ∀ a ∈ ps, 0 < a.a-9 ∧ valid b a = true

theorem need_positive (b : Band) (n : Int) (hb : Base b) (hn : b.ref ≤ n) :
    0 < need b n := by
  obtain ⟨h,k,_⟩ := hb
  have h₁ := Int.mul_nonneg (show 0 ≤ n-b.ref by omega) (Int.le_of_lt k)
  have h₂ := sq0 (n-b.ref)
  have eq : need b n = need b b.ref + (n-b.ref)*deriv b +
      250000*((n-b.ref)*(n-b.ref)) := by unfold need deriv; grind
  omega

theorem row_positive (b : Band) (a : Profile) (n z c : Int)
    (hd : 0 < a.a-9) (hv : valid b a = true) (hn : b.ref ≤ n) (ht : a.a ≤ b.top)
    (hp : 0 < pay b a) (hc : 0 < c) (hl : arg b b.l*c ≤ z) (hr : z ≤ arg b b.r*c) :
    arg b b.r < xval b a ∧ 0 < poly b n a z c := by
  have hw : 0 < width b := by unfold width; omega
  have hu : 0 < ratio b a := Int.mul_pos (Int.mul_pos hw hd) hp
  unfold valid at hv
  simp only [show ¬b.top < a.a by omega, show ¬ratio b a ≤ 0 by omega, ite_false,
    Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hw'⟩ := hv
  have h0 : 0 < poly b b.ref a z c := by
    unfold poly
    exact above _ _ _ _ _ _ _ _ h₁ hu hc hl hr hw'
  exact ⟨h₃,extend b n a z c hn hc hr h₂ h₃ h₄ h0⟩

/-- T/c equals 1000 times the unshifted incidence parameter.
    The subtraction for a removed curve is written in the original coordinates. -/
def budget (b : Band) (n T c : Int) : Int :=
  part b*(9000000*n*(c*c)-T*T) -
    (if b.firstA = 0 then 0 else 9*(1000*b.firstA*c-T)^2)

def coord (b : Band) (T c : Int) : Int :=
  if b.firstA = 0 then T else (T-9000*c)*b.firstA

theorem coord_sub (b : Band) (t T c : Int) (hb : Base b) :
    arg b t*c - coord b T c = width b*(t*c-T) := by
  rcases hb.2.2 with h|h
  · simp [arg, coord, width, h, show max (1:Int) 0 = 1 by decide]
  · have w : width b = b.firstA := by unfold width; omega
    simp only [w, arg, coord, show b.firstA ≠ 0 by omega, ite_false]
    grind

theorem budget_scale (b : Band) (n T c : Int) (hb : Base b) :
    9000000*factor b*(n-b.firstA)*(c*c)-coord b T c*coord b T c =
      width b*budget b n T c := by
  rcases hb.2.2 with h|h
  · simp [factor, coord, width, budget, part, h, show max (1:Int) 0 = 1 by decide,
      show max (1:Int) (-9) = 1 by decide]
  · have w : width b = b.firstA := by unfold width; omega
    have k : part b = b.firstA-9 := by unfold part; omega
    simp only [budget, w, k, coord, factor, show b.firstA ≠ 0 by omega, ite_false]
    grind

/-- Equality in the original coordinates, including every factor of u and u-9. -/
theorem unscale (b : Band) (a : Profile) (n T c : Int) (hb : Base b) :
    poly b n a (coord b T c) c =
    width b*width b*(9*part b*need b n*(1000*a.a*c-T)^2 -
      (a.a-9)*pay b a*budget b n T c) := by
  unfold poly ratio xval
  rw [budget_scale b n T c hb, coord_sub b (1000*a.a) T c hb]
  grind

structure Term where
  item : Profile
  mass : Int

/-- Each term represents one curve whose profile at the chosen price
    has strictly positive excess. With D clearing the denominators,
    mass/D bounds 9 part (1000 a c - T)_+²/(a-9) from above. -/
def Term.validFor (ps : List Profile) (b : Band) (T c D : Int) (x : Term) : Prop :=
  x.item ∈ ps ∧ x.item.a ≤ b.top ∧ 0 < pay b x.item ∧
  9*part b*D*(max 0 (1000*x.item.a*c-T))^2 ≤ (x.item.a-9)*x.mass

def total (b : Band) (xs : List Term) : Int := (xs.map (fun x => pay b x.item)).sum
def used (xs : List Term) : Int := (xs.map Term.mass).sum

/-- Upper and lower bounds on sums. There is no assumption on which
    individual term, if any, fails the scalar comparison. -/
def SumsFor (ps : List Profile) (n T c : Int) (b : Band) : Prop :=
  0 ≤ budget b n T c ∧
    ∃ (D : Int) (xs : List Term), 0 < D ∧ (∀ x ∈ xs, Term.validFor ps b T c D x) ∧
       used xs ≤ D*budget b n T c ∧ need b n ≤ total b xs

private theorem peel (j v : Int) (h : 0 < j*j*v) : 0 < v := by
  apply Classical.byContradiction
  intro h'
  have h₁ : 0 ≤ j*j := by
    by_cases p : j ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos p p
    · exact Int.mul_nonneg (by omega) (by omega)
  have h₂ := Int.mul_nonneg h₁ (show 0 ≤ -v by omega)
  have h₃ : j*j*(-v) = -(j*j*v) := by grind
  omega

private theorem strict_mass {ps : List Profile} (b : Band) (x : Term) (n T c D : Int)
    (hb : Certified ps b) (hn : b.ref ≤ n) (hc : 0 < c) (hd : 0 < D)
    (hl : b.l*c ≤ T) (hr : T ≤ b.r*c)
    (hv : Term.validFor ps b T c D x) :
    pay b x.item * (D*budget b n T c) < need b n * x.mass := by
  obtain ⟨ha,ht,hp,hq⟩ := hv
  have hpos := need_positive b n hb.1 hn
  have hz : 0 < width b := by unfold width; omega
  have hl' : arg b b.l*c ≤ coord b T c := by
    have e := coord_sub b b.l T c hb.1
    have e' := Int.mul_nonneg (Int.le_of_lt hz) (show 0 ≤ T-b.l*c by omega)
    have e'' : width b*(T-b.l*c) = -(width b*(b.l*c-T)) := by grind
    omega
  have hr' : coord b T c ≤ arg b b.r*c := by
    have e := coord_sub b b.r T c hb.1
    have e' := Int.mul_nonneg (Int.le_of_lt hz) (show 0 ≤ b.r*c-T by omega)
    omega
  obtain ⟨hx,h⟩ := row_positive b x.item n (coord b T c) c (hb.2 _ ha).1 (hb.2 _ ha).2 hn ht hp hc hl' hr'
  have he : 0 < 1000*x.item.a*c-T := by
    unfold xval at hx
    have h₁ := Int.mul_pos (show 0 < arg b (1000*x.item.a)-arg b b.r by omega) hc
    have h₂ : (arg b (1000*x.item.a)-arg b b.r)*c =
        arg b (1000*x.item.a)*c - arg b b.r*c := by grind
    have h₃ := coord_sub b (1000*x.item.a) T c hb.1
    apply Classical.byContradiction
    intro hn'
    have h₄ := Int.mul_nonneg (Int.le_of_lt hz) (show 0 ≤ -(1000*x.item.a*c-T) by omega)
    have h₅ : width b*(-(1000*x.item.a*c-T)) = -(width b*(1000*x.item.a*c-T)) := by grind
    omega
  rw [show max 0 (1000*x.item.a*c-T) = 1000*x.item.a*c-T by omega] at hq
  rw [unscale b x.item n T c hb.1] at h
  have hu := Int.mul_pos hd (peel _ _ h)
  have hi := Int.mul_nonneg (Int.le_of_lt hpos)
    (show 0 ≤ (x.item.a-9)*x.mass-9*part b*D*(1000*x.item.a*c-T)^2 by omega)
  have id : (x.item.a-9)*(need b n*x.mass - pay b x.item*(D*budget b n T c)) =
      D*(9*part b*need b n*(1000*x.item.a*c-T)^2 -
        (x.item.a-9)*pay b x.item*budget b n T c) +
      need b n*((x.item.a-9)*x.mass-9*part b*D*(1000*x.item.a*c-T)^2) := by grind
  apply Classical.byContradiction
  intro hf
  have h₁ := Int.mul_nonneg (Int.le_of_lt (hb.2 _ ha).1)
    (show 0 ≤ pay b x.item*(D*budget b n T c)-need b n*x.mass by omega)
  have e : (x.item.a-9)*(pay b x.item*(D*budget b n T c)-need b n*x.mass) =
    -((x.item.a-9)*(need b n*x.mass-pay b x.item*(D*budget b n T c))) := by grind
  omega

private theorem sum_strict (b : Band) (xs : List Term) (G W : Int)
    (h : ∀ x ∈ xs, pay b x.item*W < G*x.mass) :
    xs = [] ∨ total b xs * W < G * used xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x ys ih =>
    right
    have h₁ := h x List.mem_cons_self
    have h₂ : total b ys * W ≤ G * used ys := by
      rcases ih (fun y hy => h y (List.mem_cons_of_mem x hy)) with he|he
      · subst ys; simp [total, used]
      · omega
    have eq₁ : total b (x::ys) * W = pay b x.item*W + total b ys*W := by
      simp only [total,List.map_cons,List.sum_cons]
      grind
    have eq₂ : G * used (x::ys) = G*x.mass + G*used ys := by
      simp only [used,List.map_cons,List.sum_cons]
      grind
    omega

theorem no_sums_for {ps : List Profile} (b : Band) (n T c : Int) (hb : Certified ps b) (hn : b.ref ≤ n)
    (hc : 0 < c) (hl : b.l*c ≤ T) (hr : T ≤ b.r*c) : ¬ SumsFor ps n T c b := by
  rintro ⟨hB,D,xs,hD,hv,h₁,h₂⟩
  have hpos := need_positive b n hb.1 hn
  have hW := Int.mul_nonneg (Int.le_of_lt hD) hB
  rcases sum_strict b xs (need b n) (D*budget b n T c)
      (fun x hx => strict_mass b x n T c D hb hn hc hD hl hr (hv x hx)) with e|e
  · subst xs
    simp [total] at h₂
    omega
  · have h₃ := Int.mul_nonneg (Int.le_of_lt hpos)
      (show 0 ≤ D*budget b n T c-used xs by omega)
    have h₄ := Int.mul_nonneg (show 0 ≤ total b xs - need b n by omega) hW
    have eq : total b xs*(D*budget b n T c) - need b n * used xs =
        need b n*(D*budget b n T c-used xs)+(total b xs-need b n)*(D*budget b n T c) := by grind
    omega

def reaches (last : Int) (b : Band) : Bool :=
  decide (0 ≤ arg b b.r ∧
    9000000*factor b*(last-b.firstA) ≤ (arg b b.r)^2)

theorem reach_bound (last : Int) (b : Band) (n T c : Int) (hb : Base b) (hn : n ≤ last)
    (hc : 0 < c) (he : reaches last b = true) (hw : 0 ≤ budget b n T c) :
    T ≤ b.r*c := by
  obtain ⟨hr,hr'⟩ := of_decide_eq_true he
  have w : 0 < width b := by unfold width; omega
  have hf : 0 ≤ factor b := by
    rcases hb.2.2 with h | h
    · simp [factor,h]
    · simp only [factor,show b.firstA ≠ 0 by omega,ite_false]
      exact Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_nonneg (show 0 ≤ 9000000*factor b by omega)
      (show 0 ≤ last-n by omega)
  have hM : 0 ≤ (arg b b.r)^2-9000000*factor b*(n-b.firstA) := by
    have e : 9000000*factor b*(last-b.firstA) =
        9000000*factor b*(n-b.firstA)+9000000*factor b*(last-n) := by grind
    omega
  have h₁ := Int.mul_nonneg hM (Int.le_of_lt (Int.mul_pos hc hc))
  have h₂ := Int.mul_nonneg (Int.le_of_lt w) hw
  have hq : 0 ≤ (arg b b.r*c)^2-coord b T c*coord b T c := by
    rw [←budget_scale b n T c hb] at h₂
    have e : ((arg b b.r)^2-9000000*factor b*(n-b.firstA))*(c*c) =
        (arg b b.r*c)^2-9000000*factor b*(n-b.firstA)*(c*c) := by grind
    omega
  apply Classical.byContradiction
  intro h
  have ht := Int.mul_pos w (show 0 < T-b.r*c by omega)
  have hneg := coord_sub b b.r T c hb
  have hs : width b*(T-b.r*c) = -(width b*(b.r*c-T)) := by grind
  have h₃ := Int.mul_nonneg hr (Int.le_of_lt hc)
  have h₄ := Int.mul_pos (show 0 < coord b T c - arg b b.r*c by omega)
    (show 0 < coord b T c + arg b b.r*c by omega)
  have eq : (coord b T c - arg b b.r*c)*(coord b T c + arg b b.r*c)
      = coord b T c*coord b T c-(arg b b.r*c)^2 := by grind
  omega

end OrchardRange

#print axioms OrchardRange.unscale
#print axioms OrchardRange.row_positive
#print axioms OrchardRange.no_sums_for
