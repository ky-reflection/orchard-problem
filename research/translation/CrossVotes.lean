import Orchard.CrossBill
import Orchard.RimUpper
import Mathlib.Logic.Equiv.Fintype

/-!
A common vote from transverse strips. The seed, voter, target and
permutation are real points and maps; no group labels occur in the test.
-/
noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.Votes
open OrchardPlane (Form)
open Orchard.Dual (Spans)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {S W : Finset Point} {p x z : Point} {d e : Run} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {g : Point → G} {κ δ : G} {T : Equiv.Perm Point}

def Cell (S W : Finset Point) (T : Equiv.Perm Point) (x z : Point) : Prop :=
  x ∈ W ∧ z ∈ W ∧ T.symm x ∈ W ∧ T z ∈ W ∧
    ∃ t ∈ W, Regular S x z t ∧ Regular S (T.symm x) (T z) t

-- This filter does not mention a proposed permutation. All products
-- must still be exact triples of the full original configuration S.
def Ballot (S W : Finset Point) (a b x z w : Point) : Prop :=
  a ∈ W ∧ b ∈ W ∧ x ∈ W ∧ z ∈ W ∧ w ∈ W ∧
    ∃ y ∈ W, ∃ t ∈ W, ∃ r ∈ W,
      Regular S a x t ∧ Regular S b t y ∧ Regular S x z r ∧ Regular S y r w

theorem ballot_of_cells (a : Cell S W T x p) (b : Cell S W T x z) :
    Ballot S W p (T p) x z (T z) := by
  obtain ⟨hx,hp,hy,hb,t,ht,h,h'⟩ := a
  obtain ⟨_,hz,_,hw,r,hr,k,k'⟩ := b
  exact ⟨hp,hb,hx,hz,hw,_,hy,t,ht,r,hr,h.swap,h'.swap.swap_last,k,k'.swap_last⟩

def Shift (W : Finset Point) (g : Point → G) (δ : G) (T : Equiv.Perm Point) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, g b = g a + δ → T a = b

def Unanimous (S W : Finset Point) (p : Point) (T : Equiv.Perm Point) : Prop :=
  ∀ x z w, Ballot S W p (T p) x z w → w = T z

theorem unanimous (hm : GroupModel W κ g) (ht : Shift W g δ T)
    (hd : g (T p) = g p + δ) : Unanimous S W p T := by
  rintro x z w ⟨hp,hb,hx,hz,hw,y,hy,t,ht',r,hr,h₁,h₂,h₃,h₄⟩
  symm
  apply ht _ hz _ hw
  have e₁ := h₁.sum hm hp hx ht'
  have e₂ := h₂.sum hm hb ht' hy
  have e₃ := h₃.sum hm hx hz hr
  have e₄ := h₄.sum hm hy hr hw
  calc
    g w = g z + δ + ((g y + g r + g w) - (g x + g z + g r)) +
         ((g p + g x + g t) - (g (T p) + g t + g y)) := by rw [hd]; abel
    _ = g z + δ := by rw [e₁,e₂,e₃,e₄]; abel

theorem extend (hm : GroupModel W κ g) (hw : W ⊆ S) (δ : G) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ Shift W g δ T := by
  let I := {u : W × W // g u.2 = g u.1 + δ}
  let a : I → S := fun u => ⟨u.val.1,hw u.val.1.property⟩
  let b : I → S := fun u => ⟨u.val.2,hw u.val.2.property⟩
  have ha : Function.Injective a := by
    intro u v h
    have he : u.val.1.val = v.val.1.val := congrArg (fun t : S => t.val) h
    refine Subtype.ext (Prod.ext (Subtype.ext he) (Subtype.ext (hm.inj u.val.2.property v.val.2.property ?_)))
    rw [u.property,v.property,he]
  have hb : Function.Injective b := by
    intro u v h
    have he : u.val.2.val = v.val.2.val := congrArg (fun t : S => t.val) h
    refine Subtype.ext (Prod.ext (Subtype.ext (hm.inj u.val.1.property v.val.1.property ?_)) (Subtype.ext he))
    apply add_right_cancel (b := δ)
    rw [← u.property,← v.property,he]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let T := Equiv.Perm.ofSubtype σ
  have he (x : Point) (hx : x ∈ S) : T x = (σ ⟨x,hx⟩).val := by
    exact Equiv.Perm.ofSubtype_apply_of_mem σ hx
  refine ⟨T,fun x hx => (he x hx).symm ▸ (σ ⟨x,hx⟩).property,?_⟩
  intro x hx y hy hy'
  rw [he x (hw hx)]
  exact congrArg Subtype.val (hσ ⟨(⟨x,hx⟩,⟨y,hy⟩),hy'⟩)

def targets (S W : Finset Point) (T : Equiv.Perm Point) (x : Point) :=
  W.filter (Cell S W T x)

variable {i : ℕ}

theorem adjacent (h : Labelled S W κ g x e) (ht : Shift W g (e.delta x g) T)
    (hi : i+1 < e.m) :
    Cell S W T x (e.q i) ∧ Cell S W T x (e.r (i+1)) := by
  have hy : T.symm x = e.u := by
    apply T.symm_apply_eq.mpr
    symm
    apply ht _ h.up _ h.pivot
    unfold Run.delta
    abel
  have hq := ht _ (h.first (i := i) (by omega)) _ (h.first hi) (h.first_step hi)
  have hr := ht _ (h.second hi) _ (h.second (i := i) (by omega))
    (by rw [h.second_step hi]; abel)
  unfold Cell
  rw [hy,hq,hr]
  exact ⟨⟨h.pivot,h.first (by omega),h.up,h.first hi,_,h.second (by omega),
      h.valid.central i (by omega),h.valid.plus i hi⟩,
    h.pivot,h.second hi,h.up,h.second (by omega),_,h.first hi,
      (h.valid.central (i+1) hi).swap_last,(h.valid.plus i hi).swap_last⟩

theorem row_size (h : Labelled S W κ g x e) (ht : Shift W g (e.delta x g) T) :
    2*(e.m-1) ≤ (targets S W T x).card := by
  have sub : e.partners ⊆ targets S W T x ∪ {e.q (e.m-1),e.r 0} := by
    intro z hz
    have hm := h.inside (mem_union_left _ hz)
    rcases Run.partners_cases hz with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · by_cases hu : j+1 < e.m
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,(adjacent h ht hu).1⟩)
      exact mem_union_right _ (mem_insert.mpr (.inl (congrArg e.q (by omega))))
    · cases j with
      | zero => exact mem_union_right _ (by simp)
      | succ j => exact mem_union_left _ (mem_filter.mpr ⟨hm,(adjacent h ht hj).2⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have := card_insert_le (e.q (e.m-1)) {e.r 0}
  rw [card_singleton] at this
  rw [h.valid.card] at hc
  omega

-- Every deep return counts for the *same* T, even if its orientation differs.
theorem crossing_on (hs : Spans S)
    (h : Labelled S W κ g p d)
    (ht : Shift W g (-d.delta p g) T)
    {m : ℕ} (hm : ReturnAt S W p x d m) (hn : m ≠ 0) :
    Cell S W T x p ∧ 2*(m-1) ≤ (targets S W T x).card := by
  obtain ⟨⟨i,hi⟩,e,j,hj,he,hc⟩ := hm hn
  have h' : Labelled S W κ g x e := ⟨hj.valid,h.model,he⟩
  have hd : e.delta x g = -d.delta p g ∨ e.delta x g = d.delta p g := by
    rcases hi with hi|hi
    · exact (h.transverse_step hs hi hj).symm
    · have eq := h.flip.transverse_step hs hi hj
      rwa [h.flip_delta,neg_neg] at eq
  have hb := hj.bound
  rw [← hj.partner]
  rcases hd with hd|hd
  · rw [← hd] at ht
    exact ⟨(adjacent h' ht (i := j+1) hb).1,
      le_trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hc 1)) (row_size h' ht)⟩
  · have ht' : Shift W g (e.flip.delta x g) T := by
      rwa [h'.flip_delta,hd]
    exact ⟨(adjacent h'.flip ht' (i := j) (show j+1 < e.m by omega)).2,
      le_trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hc 1)) (row_size (e := e.flip) h'.flip ht')⟩

theorem crossing (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (h : Labelled S (smoothSet S F) κ g p d)
    (ht : Shift (smoothSet S F) g (-d.delta p g) T)
    {m : ℕ} (hm : CrossScore S p x d m) (hn : m ≠ 0) :
    Cell S (smoothSet S F) T x p ∧ 2*(m-1) ≤ (targets S (smoothSet S F) T x).card := by
  exact crossing_on hs h ht (hm.return_at hs hf hl) hn

def credit (S W : Finset Point) (T : Equiv.Perm Point) (p : Point) (k : ℕ) (x : Point) :=
  if Cell S W T x p then min (2*k) (targets S W T x).card else 0

def mass (S W X : Finset Point) (T : Equiv.Perm Point) (p : Point) (k : ℕ) :=
  ∑ x ∈ X, credit S W T p k x

def price (k : ℕ) : Quote := ⟨k,k+1,1,0,0,0⟩

theorem agreement_on (c : ArrangementRuns S) (hs : Spans S)
    (h : Labelled S W κ g p d) (hw : W ⊆ S)
    (ret : ∀ x, ReturnAt S W p x d (c.reciprocal p d x)) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T p = d.u ∧ T p ≠ p ∧
      (∀ i, i+1 < d.m → T (d.q (i+1)) = d.q i ∧ T (d.r i) = d.r (i+1)) ∧
      Unanimous S W p T ∧
      ∀ k, 2 * (∑ x ∈ d.partners, (price k).score (c.reciprocal p d x)) ≤
        mass S W d.partners T p k := by
  obtain ⟨T,hT,ht⟩ := extend h.model hw (-d.delta p g)
  have ha : T p = d.u := ht _ h.pivot _ h.up (by unfold Run.delta; abel)
  have hn : d.u ≠ p := by
    have hh := h.valid.rows_card
    intro he
    simp [Run.rows,he] at hh
    have := card_insert_le p {d.v}
    rw [card_singleton] at this
    omega
  refine ⟨T,hT,ha,ha ▸ hn,?_,unanimous h.model ht (by rw [ha]; unfold Run.delta; abel),?_⟩
  · intro i hlt
    exact ⟨ht _ (h.first hlt) _ (h.first (i := i) (by omega))
      (by rw [h.first_step hlt]; abel),
      ht _ (h.second (i := i) (by omega)) _ (h.second hlt)
        (by rw [h.second_step hlt]; abel)⟩
  intro k
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  by_cases he : c.reciprocal p d x = 0
  · simp [he,price,Quote.score,clipValue]
  obtain ⟨hg,hh⟩ := crossing_on hs h ht (ret x) he
  rw [credit,ite_eq_left hg]
  unfold price Quote.score clipValue
  simp only
  omega

theorem agreement (c : ArrangementRuns S) (hs : Spans S)
    (hv : d.Valid S p) (hf : Supports p d.partners F) (hl : F.noLine) :
    ∃ T : Equiv.Perm Point, (∀ x ∈ S, T x ∈ S) ∧ T p = d.u ∧ T p ≠ p ∧
      (∀ i, i+1 < d.m → T (d.q (i+1)) = d.q i ∧ T (d.r i) = d.r (i+1)) ∧
      Unanimous S (smoothSet S F) p T ∧
      ∀ k, 2 * (∑ x ∈ d.partners, (price k).score (c.reciprocal p d x)) ≤
        mass S (smoothSet S F) d.partners T p k := by
  let C : Curve := ⟨F,hf.1,hl⟩
  have hi : d.region p ⊆ smoothSet S F := hv.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hi (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let o : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup o (medial C)
  have h : Labelled S (smoothSet S F) (star o o) (label o) p d :=
    ⟨hv,group_model o (medial C) S,hi⟩
  exact agreement_on c hs h (smoothSet_subset S F)
    (fun x => (c.reciprocal_cross p d x).return_at hs hf hl)

#print axioms agreement

end Orchard.RealRows.Votes
