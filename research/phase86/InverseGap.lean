import research.phase86.PoleStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace OrchardAudit86.GP
open PoleStep Finset

noncomputable def invAt (x y : ℝ) := (y-x)⁻¹

theorem inv_pair {x l r z : ℝ} {Y : Finset ℝ} (g : Neighbors Y x l)
    (hr : r ∈ Y) (hz : z ∈ Y) (xr : r ≠ x) (xz : z ≠ x)
    (lr : r ≠ l) (lz : z ≠ l) :
    0 < (invAt x r - invAt x l)*(invAt x z - invAt x l) := by
  have sq : 0 < ((r-x)*(z-x)*(l-x))^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xr)
      (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr g.2.2.1.symm))
  apply pos_of_mul_pos_left _ sq.le
  have eq : (invAt x r - invAt x l)*(invAt x z - invAt x l)*
      ((r-x)*(z-x)*(l-x))^2 = (r-x)*(r-l)*((z-x)*(z-l)) := by
    have := sub_ne_zero.mpr g.2.2.1.symm
    have := sub_ne_zero.mpr xr
    have := sub_ne_zero.mpr xz
    unfold invAt
    field_simp
    ring
  rw [eq]
  have u := mul_ne_zero (sub_ne_zero.mpr xr) (sub_ne_zero.mpr lr)
  have v := mul_ne_zero (sub_ne_zero.mpr xz) (sub_ne_zero.mpr lz)
  rcases g.2.2.2 with e|e
  · exact mul_pos ((e _ hr).lt_of_ne u.symm) ((e _ hz).lt_of_ne v.symm)
  exact mul_pos_of_neg_of_neg ((e _ hr).lt_of_ne u) ((e _ hz).lt_of_ne v)

theorem inv_between {x l r z : ℝ} {Y : Finset ℝ} (g : Neighbors Y x l)
    (f : Neighbors Y x r) (ne : l ≠ r)
    (hz : z ∈ Y) (xz : z ≠ x) (lz : z ≠ l) (rz : z ≠ r) :
    (invAt x l < invAt x z ∧ invAt x z < invAt x r) ∨
    (invAt x r < invAt x z ∧ invAt x z < invAt x l) := by
  have t := inv_pair g f.2.1 hz f.2.2.1.symm xz ne.symm lz
  have u := inv_pair f g.2.1 hz g.2.2.1.symm xz ne rz
  rcases mul_pos_iff.mp t with h|h <;> rcases mul_pos_iff.mp u with k|k <;>
    first | left; constructor <;> linarith | right; constructor <;> linarith

theorem inv_strict {x l r a b : ℝ} {Y : Finset ℝ} (g : Neighbors Y x l)
    (f : Neighbors Y x r) (ne : l ≠ r)
    (ha : a ∈ Y ∧ a ≠ x ∧ a ≠ l ∧ a ≠ r) (hb : b ∈ Y ∧ b ≠ x ∧ b ≠ l ∧ b ≠ r) :
    |invAt x a - invAt x b| < |invAt x l - invAt x r| := by
  have u := inv_between g f ne ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  have v := inv_between g f ne hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  rw [abs_lt]
  have p := le_abs_self (invAt x l - invAt x r)
  have q := neg_le_abs (invAt x l - invAt x r)
  rcases u with u|u <;> rcases v with v|v <;> constructor <;> linarith

/-- Four increasing arguments cannot have strictly alternating signs on a quadratic. -/
theorem quadratic_no_abab (a b c x y z w : ℝ) (e : x < y) (f : y < z) (g : z < w)
    (hx : a*x^2+b*x+c < 0) (hy : 0 < a*y^2+b*y+c)
    (hz : a*z^2+b*z+c < 0) (hw : 0 < a*w^2+b*w+c) : False := by
  have t : 0 < a*(x+y)+b := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr e).le
    nlinarith only [hx,hy]
  have u : a*(y+z)+b < 0 := by
    apply neg_of_mul_neg_right _ (sub_pos.mpr f).le
    nlinarith only [hy,hz]
  have v : 0 < a*(z+w)+b := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr g).le
    nlinarith only [hz,hw]
  rcases le_total a 0 with h|h
  · nlinarith only [u,v,mul_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr (f.trans g)).le]
  nlinarith only [t,u,mul_nonneg h (sub_pos.mpr (e.trans f)).le]

#print axioms inv_pair
#print axioms inv_strict
#print axioms quadratic_no_abab
end OrchardAudit86.GP
