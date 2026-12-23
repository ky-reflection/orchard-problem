import research.translation.Subcritical
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

variable {C : Curve} {S : Finset Point} {B : Finset (Pt C)}

theorem two_marks (o : Pt C) (cl : letI := asGroup o (medial C); CompletionClosed (star o o) B)
    {E : Point} (he : E ∈ external S (B.image Pt.rep)) :
    incidentLines (retained S (B.image Pt.rep)) E 2 ⊆ gridMarks B E := by
  let _ := asGroup o (medial C)
  let W := smoothSet S C.F
  have eq : retained S (B.image Pt.rep) = Orchard.retained W (label o) B := by
    ext x
    constructor
    · intro h
      have s := retained_smooth S B h
      obtain ⟨y,hy,e⟩ := mem_image.mp (mem_filter.mp h).2
      exact mem_filter.mpr ⟨s,Pt.ext (e.trans (label_rep o s).symm) ▸ hy⟩
    intro h
    obtain ⟨s,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_smoothSet.mp s).1,mem_image.mpr ⟨_,k,label_rep o s⟩⟩
  unfold external at he
  rw [eq] at he ⊢
  intro l hi
  have he' : E ∈ S \ smoothSet S C.F := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun hw => ?_⟩
    have hh := (group_model o (medial C) S).outlier_lines cl
      (E := E) (mem_sdiff.mpr ⟨hw,(mem_sdiff.mp he).2⟩)
    exact notMem_empty _ (hh ▸ hi)
  obtain ⟨⟨hl,hcard⟩,hel⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hi
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn
    (Orchard.retained W (label o) B) l).card by omega)
  obtain ⟨hp,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hql⟩ := mem_pointsOn.mp hq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hz,h₁,h₂⟩ := grid_secant o he' hp hq hpq hl hpl hql hel
  rw [gridMarks,ite_eq_right hz,mem_gridDirections]
  exact ⟨_,hp',_,hq',fun h => hpq (label_inj o S hp hq h),h₁,h₂⟩

theorem correction_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {κ : G} {U X : Finset G} (cl : CompletionClosed κ U) (sub : X ⊆ U)
    (two : ∀ t : G, (U.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (three : (flexes κ X).card ≤ 3) :
    correction κ U X ≤ (missingPairs κ (U \ X)).card + 12*(U \ X).card + 6 := by
  let f (t : G) := U.filter fun y => (2 : ℕ) • y = κ - t
  have h : X \ tangentPoints κ X ⊆ (U \ X).biUnion f := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_biUnion.mpr ⟨κ-(x+x),mem_sdiff.mpr ⟨cl _ (sub a) _ (sub a),
      fun n => b (mem_filter.mpr ⟨a,n⟩)⟩,mem_filter.mpr ⟨sub a,by rw [two_nsmul,sub_sub_cancel]⟩⟩
  have e := (card_le_card h).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ 4 fun _ _ => two _))
  rw [smul_eq_mul] at e
  unfold correction
  omega

def shift (n w D : ℕ) : ℝ := ((w:ℝ)+2)*n-2*D

theorem arithmetic {a e r n m c D T U k : ℕ}
    (pa : 6*T+2*D+n=n*n) (na : e+a=n)
    (pure : 6*U + (r+3)*a = a*a + c)
    (lower : U ≤ T+e*k) (upper : T ≤ U+e*k+e.choose 2)
    (lo : m ≤ c) (hi : c ≤ m+12*r+6) :
    (m:ℝ)-6*(r+2*(e:ℝ))*k ≤ shift n (r+2*e) D ∧
    shift n (r+2*e) D ≤ m+4*(e:ℝ)*(r+e)+12*(r+2*(e:ℝ))+6+6*(r+2*(e:ℝ))*k := by
  have h : 2*e.choose 2 ≤ e*e := by rw [twice_choose_two]; exact Nat.mul_le_mul_left _ (by omega)
  subst n
  unfold shift
  push_cast
  have j := Nat.cast_le (α := ℝ) |>.mpr h
  have p := congrArg (Nat.cast : ℕ → ℝ) pa
  have q := congrArg (Nat.cast : ℕ → ℝ) pure
  have x := Nat.cast_le (α := ℝ) |>.mpr lower
  have y := Nat.cast_le (α := ℝ) |>.mpr upper
  have z := Nat.cast_le (α := ℝ) |>.mpr lo
  have t := Nat.cast_le (α := ℝ) |>.mpr hi
  push_cast at j p q x y z t
  constructor <;> nlinarith only [j,p,q,x,y,z,t,Nat.cast_nonneg (α := ℝ) e,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (Nat.cast_nonneg r),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (Nat.cast_nonneg k),sq_nonneg (e:ℝ)]

def Window (S : Finset Point) (w e m k : ℕ) : Prop :=
  (m:ℝ)-6*(w:ℝ)*k ≤ shift S.card w (defects S) ∧
  shift S.card w (defects S) ≤ m+4*(e:ℝ)*(w-e : ℝ)+12*w+6+6*(w:ℝ)*k

theorem window (S : Finset Point) (o : Pt C) (ne : B.Nonempty)
    (cl : letI := asGroup o (medial C); CompletionClosed (star o o) B)
    {k : ℕ} (cap : ∀ p : Point, (gridMarks B p).card ≤ k) :
    letI := asGroup o (medial C)
    let H := B.image Pt.rep
    let R := B \ (retained S H).image (label o)
    Window S (cost S H) (outside S H) (missingPairs (star o o) R).card k := by
  let _ := asGroup o (medial C)
  let H := B.image Pt.rep
  let A := retained S H
  let X := A.image (label o)
  let r := holes S H
  let e := outside S H
  have par : Parent H := ⟨C,o,B,ne,cl,rfl⟩
  have sub : X ⊆ B := by unfold X A H; rw [retained_labels]; exact inter_subset_right
  have rX : (B \ X).card = r := by
    unfold X A H
    rw [retained_labels,sdiff_inter_self_right,hole_count]
    rfl
  have hm := (group_model o (medial C) S).restrict (retained_smooth S B)
  have j := pure_identity hm cl sub
  change 2*defects A + correction (star o o) B X = ((B \ X).card+2)*A.card at j
  rw [rX] at j
  have pure : 6*triples A + (r+3)*A.card = A.card*A.card + correction (star o o) B X := by
    nlinarith only [pair_balance A,j]
  have lo : triples A ≤ triples S+e*k := by
    have l := lost_le (retained_subset S H) (k := k) (fun p hp =>
      (card_le_card ((deletion par hp).1.trans (rays_marks (ext_not hp)))).trans (cap p))
    change lost S A ≤ (external S H).card*k at l
    rw [ext_card] at l
    change lost S A ≤ e*k at l
    have := balance S A
    omega
  have hi : triples S ≤ triples A+e*k+e.choose 2 := by
    have add := triples_union_le (show Disjoint (S \ A) A from sdiff_disjoint)
      (fun p hp => (card_le_card (two_marks o cl hp)).trans (cap p))
    rw [union_sdiff_of_subset (retained_subset S H : A ⊆ S),
      show (S \ A).card = e from ext_card S H] at add
    exact add
  have h := correction_le cl sub (twice_le_four o (medial C) B) (flexes_le_three o (medial C) X)
  rw [rX] at h
  have b := arithmetic (pair_balance S) (show e+A.card = S.card from outside_count S H)
    pure lo hi (by unfold correction; omega : (missingPairs (star o o) (B \ X)).card ≤
      correction (star o o) B X) h
  change Window S (r+2*e) e (missingPairs (star o o) (B \ X)).card k
  unfold Window
  push_cast
  rw [show (r:ℝ)+2*e-e = r+e by ring]
  exact b

theorem uniform : ∃ C₀ : ℕ, ∀ {K : Curve} (o : Pt K) (B : Finset (Pt K)), B.Nonempty →
    (letI := asGroup o (medial K); CompletionClosed (star o o) B) →
    ∃ k : ℕ, k^36 ≤ C₀*B.card^17 ∧ ∀ p : Point, (gridMarks B p).card ≤ k := by
  obtain ⟨D,h⟩ := Orchard.ZeroCount.grid_power
  refine ⟨D,?_⟩
  intro K o B ne cl
  let _ := asGroup o (medial K)
  let g (p : Point) := (gridMarks B p).card
  have b (p : Point) := h B (gridClosed_of_completion o cl) ne p
  have t : BddAbove (Set.range g) := by
    refine ⟨D*B.card^17,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (Nat.le_self_pow (by decide : 36 ≠ 0) _).trans (b p)
  obtain ⟨p,hp⟩ := Nat.sSup_mem (Set.range_nonempty g) t
  exact ⟨g p,b p,fun q => hp.symm ▸ le_csSup t (Set.mem_range_self q)⟩

end Spectrum.Band
end Orchard.RealRows.TheoremC
