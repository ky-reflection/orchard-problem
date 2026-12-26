import research.phase86.AnchorGroup
import research.phase86.APGeo
import Orchard.Budget

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard PoleStep

def offset (τ : ℝ) (p q : Point) := q.1-p.1 + τ*(q.2-p.2)
def slope (τ : ℝ) (p q : Point) := (q.2-p.2)/offset τ p q
def Cut (S : Finset Point) (τ : ℝ) :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → offset τ p q ≠ 0
def columns (S : Finset Point) (τ : ℝ) (p : Point) :=
  (S.erase p).image (slope τ p)
def marks (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) (p : Point) :=
  ((S.erase p).filter fun q => line p q ∉ V).image (slope τ p)

theorem cut_exists (S : Finset Point) : ∃ τ, Cut S τ := by
  let bad := S.offDiag.image fun x => (x.1.1-x.2.1)/(x.2.2-x.1.2)
  obtain ⟨u,_,hu⟩ := exists_max_image (insert 0 bad) id (insert_nonempty _ _)
  let τ := u+1
  have h : τ ∉ bad := fun hm => (show u < τ by unfold τ; linarith).not_ge
    (hu τ (mem_insert_of_mem hm))
  refine ⟨τ,fun p hp q hq ne e => ?_⟩
  unfold offset at e
  by_cases hq' : q.2-p.2 = 0
  · rw [hq',mul_zero,add_zero] at e
    exact ne (Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp hq').symm)
  · apply h
    exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,ne⟩,
      (div_eq_iff hq').mpr (by dsimp; linarith)⟩

variable {S : Finset Point} {V : Finset (Set Point)} {τ : ℝ}

theorem point_line {p q r : Point} (cut : Cut S τ)
    (hp : p ∈ S) (hq : q ∈ S.erase p) (hr : r ∈ S.erase p) :
    slope τ p q = slope τ p r ↔ line p q = line p r := by
  obtain ⟨nq,mq⟩ := mem_erase.mp hq
  obtain ⟨nr,mr⟩ := mem_erase.mp hr
  unfold slope
  rw [div_eq_div_iff (cut p hp q mq nq.symm) (cut p hp r mr nr.symm)]
  unfold offset
  constructor
  · intro h
    refine line_unique ⟨p,q,nq.symm,rfl⟩ (left_mem_line _ _) ?_ nr.symm
    rw [mem_line,Collinear]
    nlinarith only [h]
  · intro h
    have h' : r ∈ line p q := h.symm ▸ right_mem_line _ _
    rw [mem_line,Collinear] at h'
    nlinarith only [h']

theorem mark_count (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ) :
    ∑ p ∈ S, (marks S V τ p).card ≤ 2 * defects S + 6*(tripleLines S \ V).card := by
  let F := S.offDiag.filter fun x => line x.1 x.2 ∉ V
  have bound : F.card ≤ 2*defects S + 6*(tripleLines S \ V).card := by
    have sub : F ⊆ defectPairs S ∪ linePairs S (tripleLines S \ V) := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      by_cases ht : line z.1 z.2 ∈ tripleLines S
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,mem_sdiff.mpr ⟨ht,hn⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hz,ht⟩)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_defectPairs,card_linePairs S (fun l hl => (mem_tripleLines.mp (mem_sdiff.mp hl).1).1)]
    apply Nat.add_le_add_left
    have f (l : Set Point) (hl : l ∈ tripleLines S \ V) :
        (pointsOn S l).card*((pointsOn S l).card-1) = 6 := by
      rw [(mem_tripleLines.mp (mem_sdiff.mp hl).1).2]
    rw [sum_congr rfl f]
    simp [mul_comm]
  apply le_trans _ bound
  have eq := sum_fiberwise_of_maps_to (s := F) (g := Prod.fst) (t := S)
    (fun z hz => (mem_offDiag.mp (mem_filter.mp hz).1).1) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  rw [← eq]
  apply sum_le_sum
  intro p hp
  apply card_image_le.trans
  apply card_le_card_of_injOn (Prod.mk p)
  · intro q hq
    obtain ⟨m,h⟩ := mem_filter.mp hq
    obtain ⟨ne,mq⟩ := mem_erase.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,mq,ne.symm⟩,h⟩,rfl⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2

def partners (S : Finset Point) (τ : ℝ) (p : Point) (w : ℝ) :=
  (S.erase p).filter fun q => slope τ p q = w

def observed (S : Finset Point) (τ : ℝ) (A : Point → Point → Set Point)
    (p : Point) (w : ℝ) := (partners S τ p w).image (A p)

theorem two_partners (cut : Cut S τ) (good : V ⊆ tripleLines S)
    {p : Point} (hp : p ∈ S) {w : ℝ}
    (hw : w ∈ columns S τ p) (hm : w ∉ marks S V τ p) :
    (partners S τ p w).card ≤ 2 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
  have h : line p q ∈ V := by
    by_contra e
    exact hm (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩,rfl⟩)
  have sub : partners S τ p (slope τ p q) ⊆ (pointsOn S (line p q)).erase p := by
    intro r hr
    obtain ⟨hr,eq⟩ := mem_filter.mp hr
    have ne := (mem_erase.mp hr).1
    have me := (mem_erase.mp hr).2
    have he := (point_line cut hp hr hq).mp eq
    exact mem_erase.mpr ⟨ne,mem_pointsOn.mpr ⟨me,he ▸ right_mem_line p r⟩⟩
  have bd := card_le_card sub
  rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hp,left_mem_line p q⟩),
    (mem_tripleLines.mp (good h)).2] at bd
  exact bd

/-- Support labels on consecutive unmarked original columns agree. -/
def Propagate (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) : Prop :=
  ∀ p ∈ S, ∀ x y : ℝ, Neighbors (columns S τ p) x y →
    x ∉ marks S V τ p → y ∉ marks S V τ p →
    observed S τ A p x = observed S τ A p y

theorem runs {X Z : Finset ℝ} {β : Type*} (f : ℝ → β)
    (prop : ∀ x y, Neighbors X x y → x ∉ Z → y ∉ Z → f x = f y)
    {a b : ℝ} (clear : ∀ z ∈ Z, ¬(a ≤ z ∧ z ≤ b))
    {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (ha : a ≤ x) (hb : y ≤ b) (le : x ≤ y) : f x = f y := by
  by_contra bad
  let H := X.filter fun t => x ≤ t ∧ t ≤ y ∧ f t ≠ f x
  obtain ⟨v,hv,vm⟩ := exists_min_image H id
    ⟨y,mem_filter.mpr ⟨hy,le,le_rfl,Ne.symm bad⟩⟩
  obtain ⟨mv,xv,vy,nv⟩ := mem_filter.mp hv
  have lt := lt_of_le_of_ne xv fun h => nv (congrArg f h.symm)
  let K := X.filter fun t => x ≤ t ∧ t < v
  obtain ⟨u,hu,um⟩ := exists_max_image K id
    ⟨x,mem_filter.mpr ⟨hx,le_rfl,lt⟩⟩
  obtain ⟨mu,xu,uv⟩ := mem_filter.mp hu
  have eq : f u = f x := by
    by_contra ne
    exact uv.not_ge (vm u (mem_filter.mpr ⟨mu,xu,(uv.le.trans vy),ne⟩))
  have n : Neighbors X u v := by
    refine ⟨mu,mv,uv.ne,.inl (fun z hz => ?_)⟩
    rcases le_or_gt v z with h|h
    · exact mul_nonneg (sub_nonneg.mpr (uv.le.trans h)) (sub_nonneg.mpr h)
    have lo : z ≤ u := by
      rcases le_or_gt z x with k|k
      · exact k.trans xu
      exact um z (mem_filter.mpr ⟨hz,k.le,h⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lo) (sub_nonpos.mpr h.le)
  exact nv ((prop u v n (fun z => clear u z ⟨ha.trans xu,uv.le.trans (vy.trans hb)⟩)
    (fun z => clear v z ⟨ha.trans xv,vy.trans hb⟩)).symm.trans eq)


/-- Any target changing its partner axis in an unmarked column consumes one
of the two actual support lines. Distinct such columns cannot consume the same
support line, by uniqueness of a real line through two different labels. -/
theorem bracket_of_change (cut : Cut S τ) (valid : V ⊆ tripleLines S)
    {A : Point → Point → Set Point} (prop : Propagate S V τ A)
    {p : Point} (hp : p ∈ S) {Q : Set Point} (hq : IsLine Q)
    {T : Finset ℝ}
    (change : ∀ x ∈ T, x ∉ marks S V τ p →
      ∃ q ∈ S.erase p, slope τ p q = x ∧ q ∈ Q ∧
        q ∈ A p q ∧ IsLine (A p q) ∧ A p q ≠ Q) :
    Bracket T (marks S V τ p) := by
  intro a b h
  by_contra! hm
  let U := T.filter fun t => a ≤ t ∧ t ≤ b
  have pick (x : ℝ) (hx : x ∈ U) := change x (mem_filter.mp hx).1
    (fun m => by have := hm x m (mem_filter.mp hx).2.1; exact this.not_ge (mem_filter.mp hx).2.2)
  choose! q hs he hQ hA hl hd using pick
  have mx (x : ℝ) (hx : x ∈ U) : x ∈ columns S τ p :=
    mem_image.mpr ⟨q x,hs x hx,he x hx⟩
  obtain ⟨u,hu⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) h)
  have clear : ∀ z ∈ marks S V τ p, ¬(a ≤ z ∧ z ≤ b) :=
    fun z hz h => (hm z hz h.1).not_ge h.2
  have hu' := (mem_filter.mp hu).2
  have bound : (observed S τ A p u).card ≤ 2 := card_image_le.trans
    (two_partners cut valid hp (mx u hu) (fun m => clear u m hu'))
  apply h.not_ge
  apply le_trans _ bound
  apply card_le_card_of_injOn (fun x => A p (q x))
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    have ec : observed S τ A p x = observed S τ A p u := by
      rcases le_total x u with l|l
      · exact runs _ (prop p hp) clear (mx x hx) (mx u hu) hx'.1 hu'.2 l
      exact (runs _ (prop p hp) clear (mx u hu) (mx x hx) hu'.1 hx'.2 l).symm
    change A p (q x) ∈ observed S τ A p u
    rw [← ec]
    exact mem_image.mpr ⟨q x,mem_filter.mpr ⟨hs x hx,he x hx⟩,rfl⟩
  · intro x hx y hy eq
    by_contra ne
    have diff : q x ≠ q y := fun e =>
      ne ((he x hx).symm.trans ((congrArg _ e).trans (he y hy)))
    change A p (q x) = A p (q y) at eq
    have mem : q y ∈ A p (q x) := by rw [eq]; exact hA y hy
    exact hd x hx ((line_unique (hl x hx) (hA x hx) mem diff).trans
      (line_unique hq (hQ x hx) (hQ y hy) diff).symm)

#print axioms bracket_of_change
#print axioms cut_exists
#print axioms point_line
#print axioms mark_count
#print axioms two_partners
#print axioms runs
end
end OrchardAudit86.Anchor
