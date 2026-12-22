import Orchard.CrossTips

/-! Axes are defined by all bases at the opposite pair. No shared
orientation between the three witnesses is assumed. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Sync
open Orchard.Dual (Spans IsBase)

variable {S : Finset Point} {p q r x y z : Point} {d : Run} {l m : Set Point} {i : ℕ}

private theorem other (h : d.Valid S p) (hl : IsLine l)
    (big : 4 ≤ (pointsOn S l).card) (cover : ∀ x ∈ d.partners, x ∈ l ∨ x ∈ m) :
    d.m ≤ (pointsOn S m).card := by
  let f := fun i => if d.q i ∈ l then d.r i else d.q i
  have hf : (range d.m).card ≤ (pointsOn S m).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      have hc := h.central i hi'
      apply mem_pointsOn.mpr
      unfold f
      split
      · rename_i e
        exact ⟨hc.r_mem,(cover _ (Run.r_mem hi')).resolve_left (hc.swap.swap_last.avoids hl big e)⟩
      · rename_i e
        exact ⟨hc.q_mem,(cover _ (Run.q_mem hi')).resolve_left e⟩
    · intro i hi j hj e
      have a := mem_range.mp hi
      have b := mem_range.mp hj
      by_contra hn
      unfold f at e
      split_ifs at e
      · exact h.r_ne a b hn e
      · exact h.qr_ne b a e.symm
      · exact h.qr_ne a b e
      · exact h.q_ne a b hn e
  simpa using hf

private theorem both (h : d.Valid S p) (hl : IsLine l) (hm : IsLine m)
    (cover : ∀ x ∈ d.partners, x ∈ l ∨ x ∈ m) :
    d.m ≤ (pointsOn S l).card ∧ d.m ≤ (pointsOn S m).card := by
  have sub : d.partners ⊆ pointsOn S l ∪ pointsOn S m := by
    intro x hx
    obtain ⟨y,_,hr⟩ := h.pairs x hx
    exact mem_union.mpr ((cover x hx).imp (fun e => mem_pointsOn.mpr ⟨hr.q_mem,e⟩)
      (fun e => mem_pointsOn.mpr ⟨hr.q_mem,e⟩))
  have hu := (card_le_card sub).trans (card_union_le _ _)
  rw [h.card] at hu
  have := h.five
  by_cases hb : 4 ≤ (pointsOn S l).card
  · have cm := other h hl hb cover
    exact ⟨other h hm (by omega) (fun x hx => (cover x hx).symm),cm⟩
  have cl := other h hm (by omega) (fun x hx => (cover x hx).symm)
  omega

private theorem separate (h : d.Valid S p) (hl : IsLine l) (hm : IsLine m)
    (cover : ∀ x ∈ d.partners, x ∈ l ∨ x ∈ m) (start : d.q 0 ∈ l) :
    ∀ i, i < d.m → d.q i ∈ l ∧ d.r i ∈ m := by
  obtain ⟨a,b⟩ := both h hl hm cover
  have := h.five
  have mate (j) (hj : j < d.m) (e : d.q j ∈ l) : d.r j ∈ m :=
    (cover _ (Run.r_mem hj)).resolve_left
      ((h.central j hj).swap.swap_last.avoids hl (by omega) e)
  intro j hj
  induction j with
  | zero => exact ⟨start,mate _ hj start⟩
  | succ j ih =>
    have em := (ih (by omega)).2
    have el := (cover _ (Run.q_mem hj)).resolve_right
      ((h.plus j hj).swap_last.swap.swap_last.avoids hm (by omega) em)
    exact ⟨el,mate _ hj el⟩

theorem split_axes (h : d.Valid S p) (ht : TwoLines d.partners) :
    ∃ l m, IsLine l ∧ IsLine m ∧ d.m ≤ (pointsOn S l).card ∧
      d.m ≤ (pointsOn S m).card ∧ ∀ j, j < d.m → d.q j ∈ l ∧ d.r j ∈ m := by
  obtain ⟨l,m,hl,hm,hc⟩ := ht
  obtain ⟨a,b⟩ := both h hl hm hc
  have := h.five
  rcases hc _ (Run.q_mem (show 0 < d.m by omega)) with e|e
  · exact ⟨l,m,hl,hm,a,b,separate h hl hm hc e⟩
  · exact ⟨m,l,hm,hl,b,a,separate h hm hl (fun x hx => (hc x hx).symm) e⟩

structure View (S : Finset Point) (x y z : Point) where
  d : Run
  i : ℕ
  valid : d.Valid S x
  traced : d.Traced S x
  cover : TwoLines d.partners
  prev : 0 < i
  next : i+1 < d.m
  left : d.q i = y
  right : d.r i = z

structure Axis (S : Finset Point) (x y z : Point) (l : Set Point) : Prop where
  line : IsLine l
  rich : 5 ≤ (pointsOn S l).card
  center : z ∈ l
  bases : ∀ t, IsBase S x y t → t ∈ l

theorem Axis.swap (h : Axis S x y z l) : Axis S y x z l :=
  ⟨h.line,h.rich,h.center,fun t ht => h.bases t ht.swap⟩

namespace View
variable (w : View S x y z)

def flip : View S x z y where
  d := w.d.flip
  i := w.i
  valid := w.valid.flip
  traced := w.traced.flip
  cover := by rw [Run.partners_flip]; exact w.cover
  prev := w.prev
  next := w.next
  left := w.right
  right := w.left

include w in
theorem central : Regular S x y z := by
  have e := w.valid.central w.i (Nat.lt_of_succ_lt w.next)
  rwa [w.left,w.right] at e

def lo := w.d.r (w.i-1)
def hi := w.d.r (w.i+1)

theorem tips : IsBase S x y w.lo ∧ IsBase S x y w.hi ∧ w.lo ≠ w.hi ∧
    Regular S y w.lo w.d.u ∧ Regular S y w.hi w.d.v := by
  have := w.prev
  have := w.next
  have a := (w.traced (w.i-1) (by omega)).1
  have b := (w.traced w.i w.next).2
  have c := w.valid.plus (w.i-1) (by omega)
  have e := w.valid.minus w.i w.next
  rw [Nat.sub_add_cancel w.prev,w.left] at a c
  rw [w.left] at b e
  exact ⟨a,b,w.valid.r_ne (by omega) w.next (by omega),c.swap.swap_last,e.swap_last.swap.swap_last⟩

theorem bases (hs : Spans S) (t : Point) : IsBase S x y t ↔ t = w.lo ∨ t = w.hi := by
  obtain ⟨a,b,c,_⟩ := w.tips
  exact ⟨Dual.IsBase.pair hs w.central a b c, by rintro (rfl|rfl) <;> assumption⟩

theorem axis (hs : Spans S) : ∃ l, Axis S x y z l ∧ w.d.m ≤ (pointsOn S l).card ∧
    ∀ j, j < w.d.m → w.d.r j ∈ l := by
  obtain ⟨_,m,_,hm,_,b,hc⟩ := split_axes w.valid w.cover
  have := w.next
  refine ⟨m,⟨hm,w.valid.five.trans b,w.right ▸ (hc w.i (by omega)).2,?_⟩,b,
    fun j hj => (hc j hj).2⟩
  intro t ht
  rcases (w.bases hs t).mp ht with rfl|rfl
  · exact (hc _ (show w.i-1 < w.d.m by omega)).2
  · exact (hc _ w.next).2

include w in
theorem axis_unique (a : Axis S x y z l) (b : Axis S x y z m) : l = m := by
  obtain ⟨hl,hr,hn,_⟩ := w.tips
  exact (line_unique a.line (a.bases _ hl) (a.bases _ hr) hn).trans
    (line_unique b.line (b.bases _ hl) (b.bases _ hr) hn).symm

theorem rows (hs : Spans S) (v : View S y x z) :
    IsBase S y z w.d.u ∧ IsBase S y z w.d.v := by
  have aux (t b : Point) (ht : IsBase S x y t) (hr : Regular S y t b) : IsBase S y z b := by
    have e := v.prev
    have f := v.next
    rcases (v.bases hs t).mp ht.swap with rfl|rfl
    · have h0 := (v.valid.central (v.i-1) (by omega)).swap_last
      have he : b = v.flip.lo := hr.unique h0
      rw [he]
      exact v.flip.tips.1
    · have h0 := (v.valid.central (v.i+1) v.next).swap_last
      have he : b = v.flip.hi := hr.unique h0
      rw [he]
      exact v.flip.tips.2.1
  obtain ⟨a,b,_,c,e⟩ := w.tips
  exact ⟨aux _ _ a c,aux _ _ b e⟩

/-- Both offset centres are the intrinsic neighbours of the pivot. -/
theorem row_bases (hs : Spans S) (v : View S y x z) (t : Point) :
    IsBase S y z t ↔ t = w.d.u ∨ t = w.d.v := by
  obtain ⟨a,b⟩ := w.rows hs v
  have ne : w.d.u ≠ w.d.v := by
    intro e
    have c := w.valid.rows_card
    simp [Run.rows,e] at c
    have := card_insert_le x {w.d.v}
    simp only [card_singleton] at this
    omega
  exact ⟨Dual.IsBase.pair hs v.flip.central a b ne,by rintro (rfl|rfl) <;> assumption⟩
end View

/-- One line per original point, uniquely determined by the opposite pair. -/
def Frame (S : Finset Point) (x y z : Point) (a b c : Set Point) :=
  Axis S y z x a ∧ Axis S z x y b ∧ Axis S x y z c ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a

def Aligned (w : View S x y z) (a b c : Set Point) :=
  w.d.u ∈ a ∧ w.d.v ∈ a ∧ ∀ j, j < w.d.m → w.d.q j ∈ b ∧ w.d.r j ∈ c

theorem aligned (hs : Spans S) (w : View S x y z) (v : View S y x z)
    {a b c : Set Point} (ha : Axis S y z x a) (hb : Axis S z x y b) (hc : Axis S x y z c) :
    Aligned w a b c := by
  obtain ⟨m,hm,_,hm'⟩ := w.flip.axis hs
  obtain ⟨l,hl,_,hl'⟩ := w.axis hs
  rw [w.flip.axis_unique hm hb.swap] at hm'
  rw [w.axis_unique hl hc] at hl'
  exact ⟨ha.bases _ (w.rows hs v).1,ha.bases _ (w.rows hs v).2,fun j hj => ⟨hm' j hj,hl' j hj⟩⟩

private theorem diff (r : Regular S x y z) (a : Axis S y z x l) (b : Axis S z x y m) : l ≠ m := by
  rintro rfl
  exact r.avoids a.line (by have := a.rich; omega) a.center b.center

theorem synchronize (hs : Spans S) (w : View S x y z) (v : View S y z x) (k : View S z x y) :
    ∃ a b c, Frame S x y z a b c ∧ Aligned w a b c ∧ Aligned v b c a ∧ Aligned k c a b ∧
      ∀ l m n, Frame S x y z l m n → l = a ∧ m = b ∧ n = c := by
  obtain ⟨a,ha,_⟩ := v.axis hs
  obtain ⟨b,hb,_⟩ := k.axis hs
  obtain ⟨c,hc,_⟩ := w.axis hs
  refine ⟨a,b,c,⟨ha,hb,hc,diff w.central ha hb,diff v.central hb hc,diff k.central hc ha⟩,
    aligned hs w v.flip ha hb hc,aligned hs v k.flip hb hc ha,aligned hs k w.flip hc ha hb,?_⟩
  rintro l m n ⟨hl,hm,hn,_⟩
  exact ⟨v.axis_unique hl ha,k.axis_unique hm hb,w.axis_unique hn hc⟩

#print axioms split_axes
#print axioms View.row_bases
#print axioms synchronize
end Orchard.RealRows.Sync
