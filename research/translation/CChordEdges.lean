import research.translation.CChordOrder
import research.translation.CChordProduct
import research.translation.ConicPairs
import research.translation.SparseGrid

/-! Window incidences of almost complete chord matchings.
Every outside centre contributes many edges, and distinct source
windows have few common target windows. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Chords
open Quantization (paired missed)
variable {S T X O : Finset Point} {f : Point → ℝ} {x y z o : Point} {Q : Quad}

def Ready (S T : Finset Point) {f : Point → ℝ} (w : Windows T f) (z x : Point) :=
  x ∈ w.W ∧ paired S T z x ∧ paired S T z (w.L x) ∧ paired S T z (w.R x)

def live (S T : Finset Point) {f : Point → ℝ} (w : Windows T f) (z x : Point) :=
  Ready S T w z x ∧ ∃ y, Ready S T w z y ∧ Regular S z x y

private theorem missing_one (hT : T = X.erase o) (S : Finset Point) (p : Point) :
    (missed S T p).card ≤ (missed S X p).card + 1 := by
  subst T
  let A := missed S (X.erase o) p
  have hs : (A \ missed S X p).card ≤ ({o} : Finset Point).card := by
    apply mate_bound (S := S) p
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    have h : paired S X p x := by
      by_contra e
      exact hn (mem_filter.mpr ⟨(mem_erase.mp h1).2,e⟩)
    obtain ⟨y,hy,r⟩ := h
    have he : y = o := by_contra fun e => h2 ⟨y,mem_erase.mpr ⟨e,hy⟩,r⟩
    exact ⟨y,mem_singleton.mpr he,r⟩
  have := card_sdiff_add_card_inter A (missed S X p)
  have := card_le_card (inter_subset_right (s₁ := A) (s₂ := missed S X p))
  rw [card_singleton] at hs
  change A.card ≤ _
  omega

private theorem notReady (S : Finset Point) (w : Windows T f) (z : Point) :
    (T.filter fun x => ¬ Ready S T w z x).card ≤ 2 + 3 * (missed S T z).card := by
  let M := missed S T z
  let L := w.W.filter fun x => w.L x ∈ M
  let R := w.W.filter fun x => w.R x ∈ M
  have hl : L.card ≤ M.card := card_le_card_of_injOn w.L
    (fun x hx => (mem_filter.mp hx).2) (w.left_inj.mono (filter_subset _ _))
  have hr : R.card ≤ M.card := card_le_card_of_injOn w.R
    (fun x hx => (mem_filter.mp hx).2) (w.right_inj.mono (filter_subset _ _))
  have sub : (T.filter fun x => ¬ Ready S T w z x) ⊆ (T \ w.W) ∪ M ∪ L ∪ R := by
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    by_cases a : x ∈ w.W
    · have l := (w.left _ a).1
      have r := (w.right _ a).1
      simp only [mem_union,M,L,R,missed,mem_filter]
      unfold Ready at hx
      tauto
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h,a⟩)))
  have := card_union_le (T \ w.W) M
  have := card_union_le ((T \ w.W) ∪ M) L
  have := card_union_le ((T \ w.W) ∪ M ∪ L) R
  have := card_sdiff_add_card_eq_card w.sub
  have := w.size
  apply (card_le_card sub).trans
  change _ ≤ 2 + 3*M.card
  omega

theorem live_bound (hT : T = X.erase o) (S : Finset Point) (w : Windows T f) (z : Point) :
    T.card ≤ (T.filter (live S T w z)).card + 10 + 6 * (missed S X z).card := by
  let B := T.filter fun x => ¬ Ready S T w z x
  let A := T.filter (live S T w z)
  have hm : ((T \ A) \ B).card ≤ B.card := by
    apply mate_bound (S := S) z
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨ht,ha⟩ := mem_sdiff.mp hx
    have h : Ready S T w z x := by_contra fun e => hn (mem_filter.mpr ⟨ht,e⟩)
    obtain ⟨y,hy,r⟩ := h.2.1
    exact ⟨y,mem_filter.mpr ⟨hy,fun e => ha (mem_filter.mpr ⟨ht,h,y,e,r⟩)⟩,r⟩
  have := card_sdiff_add_card_inter (T \ A) B
  have := card_le_card (inter_subset_right (s₁ := T \ A) (s₂ := B))
  have := card_sdiff_add_card_eq_card (show A ⊆ T from filter_subset _ _)
  have hb : B.card ≤ _ := notReady S w z
  have := missing_one hT S z
  change T.card ≤ A.card + 10 + _
  omega

def Link (S O : Finset Point) {T : Finset Point} {f : Point → ℝ} (w : Windows T f)
    (x y : Point) := x ∈ w.W ∧ y ∈ w.W ∧ ∃ z ∈ O, Regular S z x y ∧
      ((Regular S z (w.L x) (w.L y) ∧ Regular S z (w.R x) (w.R y)) ∨
       (Regular S z (w.L x) (w.R y) ∧ Regular S z (w.R x) (w.L y)))

structure Setting (S X T O : Finset Point) (Q : Quad) (o : Point) : Prop where
  trace : X = Q.trace S
  trim : T = X.erase o
  outside : O = S \ X

namespace Setting
variable (e : Setting S X T O Q o)
include e

theorem onT (hx : x ∈ T) : Q.On x ∧ x ≠ o := by
  rw [e.trim,e.trace] at hx
  exact ⟨(Quad.mem_trace.mp (mem_erase.mp hx).2).2,(mem_erase.mp hx).1⟩

theorem off (hz : z ∈ O) : ¬Q.On z := by
  rw [e.outside,e.trace] at hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact fun h => b (Quad.mem_trace.mpr ⟨a,h⟩)

theorem hit (q : Chart Q o) (w : Windows T q.param) (hz : z ∈ O) (a : live S T w z x) :
    ∃ y ∈ T.filter (Link S O w x), Regular S x z y := by
  obtain ⟨⟨hx,_,⟨b,hb,hL⟩,⟨c,hc,hR⟩⟩,y,⟨hy,_,hl,hr⟩,r⟩ := a
  have pair {p t} (hp : p ∈ T) (ht : t ∈ T) (r : Regular S z p t) :
      (q.m z).rel (q.param p) (q.param t) :=
    q.chord r (e.onT hp).1 (e.onT hp).2 (e.onT ht).1 (e.onT ht).2
  have aux {t} (ht : t ∈ T) (hp : paired S T z t) :
      ∃ u ∈ T, (q.m z).rel (q.param u) (q.param t) := by
    obtain ⟨u,hu,h⟩ := hp
    exact ⟨u,hu,pair hu ht h.swap_last⟩
  have key := pair (w.sub hx) (w.sub hy) r
  have step {v t} (hv : v ∈ T) (ht : t ∈ T) (h : Regular S z v t)
      (ad : Adj T q.param x v) (ne : x ≠ v) : t = w.L y ∨ t = w.R y := by
    have nd : y ≠ t := fun hyt => ne (r.swap_last.unique (by rw [hyt]; exact h.swap_last))
    exact neighbour w hy ht nd ad (q.nonsing z (e.off hz)) key (pair hv ht h)
      (aux (w.left _ hy).1 hl) (aux (w.right _ hy).1 hr)
  obtain ⟨h1,l⟩ := w.left x hx
  obtain ⟨h2,u⟩ := w.right x hx
  have bl := step h1 hb hL l.adj.symm (fun e => l.1.ne (congrArg q.param e.symm))
  have cr := step h2 hc hR u.adj (fun e => u.1.ne (congrArg q.param e))
  have ne : b ≠ c := by
    intro eq
    rw [eq] at hL
    exact (l.1.trans u.1).ne (congrArg q.param (hL.swap_last.unique hR.swap_last))
  refine ⟨y,mem_filter.mpr ⟨w.sub hy,hx,hy,z,hz,r,?_⟩,r.swap⟩
  rcases bl with rfl|rfl <;> rcases cr with rfl|rfl <;> tauto

theorem mass (q : Chart Q o) (w : Windows T q.param) :
    Grid.mass O T (live S T w) ≤ Grid.mass T T (Link S O w) := by
  rw [Grid.transpose,Grid.rowCount,Grid.rowCount]
  refine sum_le_sum fun x _ => mate_bound (S := S) x ?_
  intro z hz
  exact e.hit q w (mem_filter.mp hz).1 (mem_filter.mp hz).2

end Setting

theorem intersections {u : Point} (e : Setting S X T O Q o) (q : Chart Q o)
    (w : Windows T q.param) (hn : 2 ≤ S.card) (hx : x ∈ T) (hu : u ∈ T) (ne : x ≠ u) :
    ((T.filter (Link S O w x)).filter (Link S O w u)).card ≤ 2 * maxLine S := by
  let Y := (T.filter (Link S O w x)).filter (Link S O w u)
  by_cases hy : Y.Nonempty
  case neg =>
    change Y.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hy,card_empty]
    omega
  obtain ⟨p,hp⟩ := hy
  obtain ⟨hp,hu',_⟩ := mem_filter.mp hp
  obtain ⟨_,hx',_⟩ := mem_filter.mp hp
  have a := (w.left x hx').2.1
  have b := (w.right x hx').2.1
  have hne : q.param x ≠ q.param u := fun he =>
    ne (q.inj (e.onT hx).1 (e.onT hx).2 (e.onT hu).1 (e.onT hu).2 he)
  obtain ⟨l,hl,f⟩ := factor_line (t := q.param (w.L u)) (u := q.param (w.R u))
    q a.ne.symm b.ne (a.trans b).ne hne
  obtain ⟨m,hm,g⟩ := factor_line (t := q.param (w.R u)) (u := q.param (w.L u))
    q a.ne.symm b.ne (a.trans b).ne hne
  have lim : (pointsOn S l ∪ pointsOn S m).card ≤ 2 * maxLine S := by
    have := card_union_le (pointsOn S l) (pointsOn S m)
    have := line_le_max hn hl
    have := line_le_max hn hm
    omega
  apply le_trans _ lim
  apply mate_bound (S := S) x
  intro y hy
  obtain ⟨hy,_,_,t,ht,huy,hut⟩ := mem_filter.mp hy
  obtain ⟨_,_,hy',z,hz,hxy,hxz⟩ := mem_filter.mp hy
  have act {i j a b d : Point} (hr : Regular S i a b) (hs : Regular S j d b)
      (ha : a ∈ T) (hb : b ∈ T) (hd : d ∈ T) :
      (product (q.m i) (q.m j)).maps (q.param a) (q.param d) :=
    maps_product (q.chord hr (e.onT ha).1 (e.onT ha).2 (e.onT hb).1 (e.onT hb).2)
      (q.chord hs (e.onT hd).1 (e.onT hd).2 (e.onT hb).1 (e.onT hb).2)
  have prod : (product (q.m z) (q.m t)).det ≠ 0 := by
    rw [det_product]
    exact mul_ne_zero (q.nonsing _ (e.off hz)) (q.nonsing _ (e.off ht))
  have base := act hxy huy hx (w.sub hy') hu
  have px := (w.left x hx').1
  have nx := (w.right x hx').1
  have py := (w.left y hy').1
  have ny := (w.right y hy').1
  have pu := (w.left u hu').1
  have nu := (w.right u hu').1
  refine ⟨z,mem_union.mpr ?_,hxy.swap.swap_last⟩
  rcases hxz with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hut with ⟨k1,k2⟩|⟨k1,k2⟩
  · exact .inl (mem_pointsOn.mpr ⟨hxy.p_mem,f z _ prod base
      (act h1 k1 px py pu) (act h2 k2 nx ny nu)⟩)
  · exact .inr (mem_pointsOn.mpr ⟨hxy.p_mem,g z _ prod base
      (act h1 k2 px py nu) (act h2 k1 nx ny pu)⟩)
  · exact .inr (mem_pointsOn.mpr ⟨hxy.p_mem,g z _ prod base
      (act h1 k2 px ny nu) (act h2 k1 nx py pu)⟩)
  · exact .inl (mem_pointsOn.mpr ⟨hxy.p_mem,f z _ prod base
      (act h1 k1 px ny pu) (act h2 k2 nx py nu)⟩)

theorem upper (e : Setting S X T O Q o) (q : Chart Q o)
    (w : Windows T q.param) (hn : 2 ≤ S.card) (ht : T.Nonempty) :
    Grid.mass T T (Link S O w) ^ 2 ≤ T.card^2 * (T.card * (2 * maxLine S + 1)) := by
  obtain ⟨x,hx,he⟩ := Grid.select T T (Link S O w) ht le_rfl le_rfl
  apply he.trans
  apply Nat.mul_le_mul_left
  rw [Grid.rowCount]
  let E := fun u => ((T.filter (Link S O w x)).filter (Link S O w u)).card
  have sum : ∑ u ∈ T.erase x, E u ≤ (T.erase x).card * (2 * maxLine S) := by
    apply sum_le_card_nsmul
    intro u hu
    obtain ⟨h,h'⟩ := mem_erase.mp hu
    exact intersections e q w hn hx h' h.symm
  have h1 : E x ≤ T.card := (card_filter_le _ _).trans (card_filter_le _ _)
  have h2 := sum_erase_add _ E hx
  have h3 := Nat.mul_le_mul_right (2 * maxLine S) (card_le_card (erase_subset x T))
  change ∑ u ∈ T, E u ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms Setting.mass
#print axioms upper

end Orchard.RealRows.TheoremC.Chords
