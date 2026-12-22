import Orchard.Cuts
import Orchard.GroupModel
import Orchard.SmallDefect

/-!
# From global defects to losses in a group-labelled subset

On a row, an uncharged off-diagonal completion failure determines a
point outside the labelled set. The third point of the original triple
recovers the column, so the exterior cost is paid at most once per row.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

variable {S W : Finset Point} {p q r : Point}

/-- Select the remaining point on an exact triple. The fallback value
    is used only to make the function total. -/
def remaining (S : Finset Point) (p q : Point) : Point :=
  if h : ∃ r, r ∈ pointsOn S (line p q) ∧ r ≠ p ∧ r ≠ q then h.choose else p

theorem remaining_eq (hrp : r ≠ p) (hrq : r ≠ q)
    (he : pointsOn S (line p q) = {p,q,r}) : remaining S p q = r := by
  have h : ∃ t, t ∈ pointsOn S (line p q) ∧ t ≠ p ∧ t ≠ q :=
    ⟨r, by simp [he], hrp, hrq⟩
  rw [remaining, dite_eq_left h]
  obtain ⟨hm, hn, hn'⟩ := h.choose_spec
  have hh : h.choose ∈ ({p,q,r} : Finset Point) := (congrArg (fun T => h.choose ∈ T) he).mp hm
  rw [mem_insert, mem_insert, mem_singleton] at hh
  exact (hh.resolve_left hn).resolve_left hn'

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {g : Point → G}

/-- Images of defective pairs in W, always tested in the full set S. -/
def labelledDefects (S W : Finset Point) (g : Point → G) : Finset (G × G) :=
  (defectBlock S W W).image fun z => (g z.1, g z.2)

namespace GroupModel

theorem bad_row {p : Point} (h : GroupModel W κ g) (hs : W ⊆ S) (hp : p ∈ W) :
    ((missingRow κ (W.image g) (g p)).filter
      fun y => (g p, y) ∉ labelledDefects S W g).card ≤ (S \ W).card + 1 := by
  let U := (missingRow κ (W.image g) (g p)).filter fun y => (g p, y) ∉ labelledDefects S W g
  have hsub : U ⊆ insert (g p) ((S \ W).image fun r => g (remaining S p r)) := by
    intro y hy
    obtain ⟨hm, hn⟩ := mem_filter.mp hy
    obtain ⟨hy, hmiss⟩ := mem_filter.mp hm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    by_cases hpq : p = q
    · exact mem_insert.mpr (Or.inl (congrArg g hpq.symm))
    have hl : line p q ∈ tripleLines S := by
      by_contra hf
      have hd : (p,q) ∈ defectPairs S :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs hp, hs hq, hpq⟩, hf⟩
      exact hn (mem_image.mpr ⟨(p,q), mem_defectBlock.mpr ⟨hd,hp,hq⟩, rfl⟩)
    obtain ⟨r, hr, hrp, hrq, hrl, he⟩ := third_point (hs hp) (hs hq) hpq hl
    have hout : r ∉ W := fun hw => hmiss
      (mem_image.mpr ⟨r, hw, ((h.rule hp hq hw hpq hrp hrq).mp hrl).symm⟩)
    have hl' := line_unique (mem_tripleLines.mp hl).1 (left_mem_line _ _) hrl hrp.symm
    have he' : pointsOn S (line p r) = {p,r,q} := by
      rw [← hl', he]
      ext x
      simp only [mem_insert, mem_singleton, or_comm (a := x = q) (b := x = r)]
    exact mem_insert.mpr (Or.inr (mem_image.mpr
      ⟨r, mem_sdiff.mpr ⟨hr, hout⟩, congrArg g (remaining_eq (Ne.symm hpq) hrq.symm he')⟩))
  exact (card_le_card hsub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem smooth_budget (h : GroupModel W κ g) (hs : W ⊆ S) (hv : Violates S) :
    SmoothBudget κ (W.image g) (S \ W).card (labelledDefects S W g) where
  subset := by
    intro z hz
    obtain ⟨⟨p,q⟩, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hp,hq⟩ := mem_defectBlock.mp hd
    exact mem_offDiag.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq,
      fun he => (mem_defectPairs.mp hd).2.2.1 (h.inj hp hq he)⟩
  symm := by
    intro x y hxy
    obtain ⟨⟨p,q⟩, hd, he⟩ := mem_image.mp hxy
    exact mem_image.mpr ⟨(q,p), defectBlock_symm hd, congrArg Prod.swap he⟩
  card := by
    rw [h.card_labels, Nat.add_comm W.card, card_sdiff_add_card_eq_card hs]
    exact (Nat.add_le_add_right card_image_le _).trans (hv.internal_budget hs)
  row := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact h.bad_row hs hp

end GroupModel
end Orchard

#print axioms Orchard.GroupModel.bad_row
#print axioms Orchard.GroupModel.smooth_budget
