import Orchard.Sweep
import Mathlib.Data.Finset.Sort

/-!
# Opening and ordering a real pencil

Use the affine parameter t on the dual wall through p with normal
(t,1+c*t). Choose c to avoid the finitely many excluded directions.
Every other original has one finite root and two originals on the
same line through p give the same root. Sorting the set of roots
retains each crossing exactly once.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def rate (p q : Point) (c : ℝ) : ℝ := q.1-p.1 + c*(q.2-p.2)

structure PencilChart (S : Finset Point) (p : Point) where
  hp : p ∈ S
  c : ℝ
  avoids : ∀ q ∈ S.erase p, rate p q c ≠ 0

variable {S : Finset Point} {p q : Point} {i j : ℕ}

theorem pencilChart_exists (hp : p ∈ S) : Nonempty (PencilChart S p) := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨c,hc⟩ := (S.image fun q => (p.1-q.1)/(q.2-p.2)).exists_notMem
  refine ⟨hp,c,?_⟩
  intro q hq he
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  unfold rate at he
  by_cases hy : q.2-p.2 = 0
  · rw [hy,mul_zero,add_zero] at he
    exact hne (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hy))
  · exact hc (mem_image.mpr ⟨q,hm,(div_eq_iff hy).mpr (by linarith only [he])⟩)

namespace PencilChart

variable (d : PencilChart S p)

def vec (t : ℝ) : V := ⟨t,1+d.c*t,-(p.1*t+p.2*(1+d.c*t))⟩

def root (q : Point) := (p.2-q.2) / rate p q d.c

def roots := (S.erase p).image d.root

def m := d.roots.card

def atIndex (i : ℕ) : ℝ :=
  if hi : i < d.m then d.roots.orderEmbOfFin rfl ⟨i,hi⟩ else 0

def L (i : ℕ) : Set Point := {q | val q (d.vec (d.atIndex i)) = 0}

theorem val_pivot (t : ℝ) : val p (d.vec t) = 0 := by simp [val,vec]

theorem eval (hq : q ∈ S.erase p) (t : ℝ) :
    val q (d.vec t) = rate p q d.c * (t-d.root q) := by
  rw [mul_sub,root,mul_div_cancel₀ _ (d.avoids q hq)]
  dsimp only [rate,val,vec]
  ring1

theorem zero (hq : q ∈ S.erase p) (t : ℝ) :
    val q (d.vec t) = 0 ↔ t = d.root q := by
  rw [d.eval hq,mul_eq_zero_iff_left (d.avoids q hq),sub_eq_zero]

theorem L_iff (hq : q ∈ S.erase p) (i : ℕ) :
    q ∈ d.L i ↔ d.atIndex i = d.root q := d.zero hq _

theorem L_isLine (i : ℕ) : IsLine (d.L i) := by
  let x := d.vec (d.atIndex i)
  have hn : x.x ≠ 0 ∨ x.y ≠ 0 := by
    by_cases h : d.atIndex i = 0
    · exact Or.inr (by simp [x,vec,h])
    · exact Or.inl h
  refine isLine_iff_linear.mpr ⟨x.x,x.y,-x.z,hn,?_⟩
  ext q
  change val q x = 0 ↔ x.x*q.1 + x.y*q.2 = -x.z
  rw [val,mul_comm q.1,mul_comm q.2,eq_neg_iff_add_eq_zero]

theorem L_pivot (i : ℕ) : p ∈ d.L i := d.val_pivot _

theorem line_eq (hq : q ∈ S.erase p) (he : d.atIndex i = d.root q) :
    line p q = d.L i :=
  (line_unique (d.L_isLine i) (d.L_pivot i) ((d.L_iff hq i).mpr he)
    (mem_erase.mp hq).1.symm).symm

theorem strict (hi : i < d.m) (hj : j < d.m) (hij : i < j) :
    d.atIndex i < d.atIndex j := by
  rw [atIndex,dite_eq_left hi,atIndex,dite_eq_left hj]
  exact (d.roots.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin d.m) < ⟨j,hj⟩ from hij)

theorem mono (hi : i < d.m) (hj : j < d.m) (hij : i ≤ j) :
    d.atIndex i ≤ d.atIndex j := by
  rcases hij.eq_or_lt with rfl | he
  · exact le_rfl
  · exact (d.strict hi hj he).le

theorem atIndex_inj (hi : i < d.m) (hj : j < d.m) (he : d.atIndex i = d.atIndex j) :
    i = j := by
  rw [atIndex,dite_eq_left hi,atIndex,dite_eq_left hj] at he
  exact congrArg Fin.val ((d.roots.orderEmbOfFin rfl).injective he)

theorem witness (hi : i < d.m) : ∃ q ∈ S.erase p, d.atIndex i = d.root q := by
  have hm : d.atIndex i ∈ d.roots := by
    rw [atIndex,dite_eq_left hi]
    exact orderEmbOfFin_mem _ _ _
  obtain ⟨q,hq,he⟩ := mem_image.mp hm
  exact ⟨q,hq,he.symm⟩

theorem index (hq : q ∈ S.erase p) : ∃ i, i < d.m ∧ d.atIndex i = d.root q := by
  have hm : d.root q ∈ d.roots := mem_image_of_mem _ hq
  have hr : d.root q ∈ Set.range (d.roots.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hm
  obtain ⟨i,he⟩ := hr
  exact ⟨i.val,i.isLt,by rw [atIndex,dite_eq_left (show i.val < d.m from i.isLt)]; exact he⟩

theorem distinct (hi : i < d.m) (hj : j < d.m) (hne : i ≠ j) : d.L i ≠ d.L j := by
  intro he
  obtain ⟨q,hq,hi'⟩ := d.witness hi
  have hj' := (d.L_iff hq j).mp (he ▸ (d.L_iff hq i).mpr hi')
  exact hne (d.atIndex_inj hi hj (hi'.trans hj'.symm))

theorem determined (hi : i < d.m) : d.L i ∈ lines S ∧ p ∈ d.L i := by
  obtain ⟨q,hq,he⟩ := d.witness hi
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  exact ⟨mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨d.hp,hm,hne.symm⟩,d.line_eq hq he⟩,
    d.L_pivot i⟩

theorem cover (hq : q ∈ S.erase p) : ∃ i, i < d.m ∧ line p q = d.L i := by
  obtain ⟨i,hi,he⟩ := d.index hq
  exact ⟨i,hi,d.line_eq hq he⟩

end PencilChart
end Orchard.Dual

#print axioms Orchard.Dual.pencilChart_exists
#print axioms Orchard.Dual.PencilChart.distinct
#print axioms Orchard.Dual.PencilChart.cover
