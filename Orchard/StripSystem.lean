import Orchard.Budget
import Orchard.SmoothRows

/-!
# Retained strips on one real point set

Each pivot has one list of partner sets. Repetitions and overlaps are
allowed. A support is a full cubic through the pivot and all the
partners. It may have line components. The exterior bound applies to
all strips at once when the target cubic has no line component.

The hypotheses left in the final cover theorem are the charge budget,
the smooth-complement exclusions, and the geometric classification of
strips without a line-free support.
-/

noncomputable section
open scoped Classical

namespace Orchard.RealRows

open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (Small total)

variable {S T : Finset Point} {p : Point} {F G : Form ℝ}

def Supports (p : Point) (T : Finset Point) (G : Form ℝ) : Prop :=
  G.full ∧ G.value p.1 p.2 = 0 ∧ ∀ q ∈ T, G.value q.1 q.2 = 0

/-- This counts the pivot as well, even if it is singular. -/
theorem Supports.card_lt (h : Supports p T F) (hp : p ∈ S) (ht : T ⊆ S.erase p) :
    T.card < (zeroSet S F).card := by
  have hm := mem_zeroSet.mpr ⟨hp,h.2.1⟩
  have hsub : T ⊆ (zeroSet S F).erase p := by
    intro q hq
    obtain ⟨hne,hqs⟩ := Finset.mem_erase.mp (ht hq)
    exact Finset.mem_erase.mpr ⟨hne,mem_zeroSet.mpr ⟨hqs,h.2.2 q hq⟩⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hm)

/-- For an exterior pivot, every support differs from the target.
    No irreducibility hypothesis on the supporting equation is used. -/
theorem Supports.nine (h : Supports p T G) (hf : F.full) (hl : F.noLine)
    (hp : F.value p.1 p.2 ≠ 0) : (zeroSet S F ∩ T).card ≤ 9 := by
  have hne : OrchardPlane.differentForms F G := by
    intro a b ha _
    refine ⟨p.1,p.2,?_⟩
    rw [h.2.1, mul_zero]
    exact mul_ne_zero ha hp
  have h₉ := OrchardPlane.affine_nine OrchardPlane.many_ordered hf hl h.1 hne
    (zeroSet S F ∩ T).toList (Finset.nodup_toList _) (by
      intro q hq
      obtain ⟨hz,ht⟩ := Finset.mem_inter.mp (Finset.mem_toList.mp hq)
      exact ⟨(mem_zeroSet.mp hz).2,h.2.2 q ht⟩)
  rwa [Finset.length_toList] at h₉

structure System (S : Finset Point) where
  strips : Point → List (Finset Point)
  partners : ∀ p ∈ S, ∀ T ∈ strips p, T ⊆ S.erase p
  supported : ∀ p ∈ S, ∀ T ∈ strips p, ∃ F, Supports p T F

/-- Only cubics reaching 130 originals require the two exclusions. -/
def CubicTests (S : Finset Point) (F : Form ℝ) : Prop :=
  130 ≤ (zeroSet S F).card →
    0 < (S \ smoothSet S F).card ∧ ¬ Small (smoothSet S F).card (S \ smoothSet S F).card

def TwoLines (T : Finset Point) : Prop :=
  ∃ l m, IsLine l ∧ IsLine m ∧ ∀ q ∈ T, q ∈ l ∨ q ∈ m

theorem line_le_max (hn : 2 ≤ S.card) {l : Set Point} (hl : IsLine l) :
    (pointsOn S l).card ≤ maxLine S := by
  by_cases hc : 2 ≤ (pointsOn S l).card
  · exact Finset.le_sup (f := fun m => (pointsOn S m).card) (mem_lines.mpr ⟨hl,hc⟩)
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hn
  have hm : line p q ∈ lines S :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,rfl⟩
  exact le_trans (by omega : (pointsOn S l).card ≤ 2)
    ((mem_lines.mp hm).2.trans (Finset.le_sup (f := fun m => (pointsOn S m).card) hm))

theorem TwoLines.card_le (h : TwoLines T) (hn : 2 ≤ S.card) (ht : T ⊆ S) :
    T.card ≤ 2 * maxLine S := by
  obtain ⟨l,m,hl,hm,h⟩ := h
  have hs : T ⊆ pointsOn S l ∪ pointsOn S m := by
    intro q hq
    apply Finset.mem_union.mpr
    exact (h q hq).imp (fun h' => mem_pointsOn.mpr ⟨ht hq,h'⟩)
      (fun h' => mem_pointsOn.mpr ⟨ht hq,h'⟩)
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have := line_le_max hn hl
  have := line_le_max hn hm
  omega

namespace System

variable (c : System S)

def union : List (Finset Point) → Finset Point
  | [] => ∅
  | T :: L => T ∪ union L

def covered (p : Point) := union (c.strips p)

def holes (p : Point) := S.erase p \ c.covered p

def pivot (p : Point) : Pivot :=
  ⟨(c.strips p).map Finset.card, (c.holes p).card⟩

def pivots : List Pivot := S.toList.map c.pivot

theorem mem_pivots {v : Pivot} : v ∈ c.pivots ↔ ∃ p ∈ S, c.pivot p = v := by
  simp only [pivots, List.mem_map, Finset.mem_toList]

theorem length_pivots : c.pivots.length = S.card := by
  rw [pivots, List.length_map, Finset.length_toList]

theorem mem_sizes {s : ℕ} :
    s ∈ (c.pivot p).sizes ↔ ∃ T ∈ c.strips p, T.card = s :=
  List.mem_map

theorem count (p : Point) : (c.pivot p).count = ((c.strips p).length : ℤ) := by
  simp only [pivot, Pivot.count, List.length_map]

theorem span (p : Point) :
    (c.pivot p).span = total (c.strips p) (fun T => (T.card : ℤ)) := by
  simp only [Pivot.span, pivot, total, List.map_map, Function.comp_def]

theorem holes_card (p : Point) : (c.pivot p).holes = ((c.holes p).card : ℤ) := rfl

private theorem union_card (A : Finset Point) (L : List (Finset Point)) :
    ((A ∩ union L).card : ℤ) ≤ total L (fun T => ((A ∩ T).card : ℤ)) := by
  induction L with
  | nil => simp [union, total]
  | cons T L ih =>
    rw [union, Finset.inter_union_distrib_left, OrchardIncidence.cons_sum]
    have := Finset.card_union_le (A ∩ T) (A ∩ union L)
    omega

/-- An arbitrary set of partners can be bounded by adding its
    intersections with the strips and the actual omissions. -/
theorem charge_subset {A : Finset Point} (ha : A ⊆ S.erase p) :
    (A.card : ℤ) ≤ total (c.strips p) (fun T => ((A ∩ T).card : ℤ)) + (c.pivot p).holes := by
  have hs : A \ c.covered p ⊆ c.holes p := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨ha h₁,h₂⟩
  have hb := Finset.card_le_card hs
  have he := Finset.card_sdiff_add_card_inter A (c.covered p)
  have hu := union_card A (c.strips p)
  rw [holes_card]
  unfold covered at hb he
  omega

theorem covers (hp : p ∈ S) : (c.pivot p).Covers S.card := by
  have h := c.charge_subset (p := p) (Finset.Subset.refl (S.erase p))
  have ht := OrchardLosses.total_le (c.strips p)
    (f := fun T => (((S.erase p) ∩ T).card : ℤ)) (g := fun T => (T.card : ℤ))
    (fun _ _ => Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_right))
  have he := Finset.card_erase_add_one hp
  rw [Pivot.Covers, span]
  omega

theorem exterior (hf : F.full) (hl : F.noLine) (hp : p ∈ offSet S F) :
    ((zeroSet S F).card : ℤ) ≤ 9 * (c.pivot p).count + (c.pivot p).holes := by
  obtain ⟨hs,hn⟩ := mem_offSet.mp hp
  have hsub : zeroSet S F ⊆ S.erase p := by
    intro q hq
    obtain ⟨hm,hz⟩ := mem_zeroSet.mp hq
    exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hz),hm⟩
  have ht := OrchardLosses.total_le (c.strips p)
    (f := fun T => ((zeroSet S F ∩ T).card : ℤ)) (g := fun _ => 9) (by
      intro T ht
      obtain ⟨G,hG⟩ := c.supported p hs T ht
      exact Int.ofNat_le.mpr (hG.nine hf hl hn))
  rw [OrchardLosses.total_const] at ht
  rw [count]
  have := c.charge_subset hsub
  omega

theorem partition (F : Form ℝ) :
    c.pivots.Perm ((zeroSet S F).toList.map c.pivot ++ (offSet S F).toList.map c.pivot) := by
  rw [pivots, ← List.map_append]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup S.nodup_toList ?_).mpr
  · intro q
    simp only [Finset.mem_toList, List.mem_append, mem_zeroSet, mem_offSet]
    exact ⟨fun h => (em _).imp (And.intro h) (And.intro h),fun h => h.elim And.left And.left⟩
  · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro p hp q hq he
    subst q
    exact (mem_offSet.mp (Finset.mem_toList.mp hq)).2
      (mem_zeroSet.mp (Finset.mem_toList.mp hp)).2

theorem cubic (hf : F.full) (hl : F.noLine) (tests : CubicTests S F) :
    OrchardTail.Cubic c.pivots S.card (zeroSet S F).card := by
  intro ha
  obtain ⟨hk,hs⟩ := tests (by omega)
  have h₁ := smooth_add_singular S F
  have h₂ := zero_add_off S F
  have h₃ := singular_le_one (S := S) hl
  have h₄ := smooth_complement S F
  have he : ((zeroSet S F).card : ℤ) - (singularSet S F).card = (smoothSet S F).card := by
    omega
  have hk' : (S.card : ℤ) - (zeroSet S F).card + (singularSet S F).card =
      (S \ smoothSet S F).card := by omega
  refine ⟨(singularSet S F).card,_,_,by omega,by omega,by omega,?_,c.partition F,?_,?_⟩
  · rwa [he,hk']
  · rw [List.length_map, Finset.length_toList]
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact c.exterior hf hl (Finset.mem_toList.mp hp)

/-- Counts use the original set, the original line multiplicities and
    the single list of pivots attached to this strip system. -/
def Budget : Prop :=
  total c.pivots Pivot.charge ≤ 87 * (S.card : ℤ) - 630 -
    384 * ((linesOfSize S 4).card : ℤ) - 76 * (richCost S : ℤ)

def Tested : Prop :=
  ∀ p ∈ S, ∀ T ∈ c.strips p, ∀ F : Form ℝ,
    Supports p T F → F.noLine → CubicTests S F

/-- A strip lacking a line-free support still needs a geometric
    classification. The conic estimates refer to these same pivots. -/
def Classified : Prop :=
  ∀ p ∈ S, ∀ T ∈ c.strips p, (∀ F : Form ℝ, Supports p T F → ¬ F.noLine) →
    TwoLines T ∨ ∃ a : ℤ, (T.card : ℤ) ≤ a ∧
      OrchardTail.Conic c.pivots S.card a (linesOfSize S 4).card (richCost S)

theorem cover (hv : Violates S) (hn : 7 ≤ S.card)
    (hb : c.Budget) (ht : c.Tested) (hc : c.Classified) :
    OrchardTail.Cover c.pivots S.card (maxLine S) (linesOfSize S 4).card (richCost S) where
  size := by rw [length_pivots]
  line := ⟨by omega, hv.maxLine_cap hn⟩
  high := ⟨by omega, by omega⟩
  budget := hb
  covers := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := c.mem_pivots.mp hv
    exact c.covers hp
  strips := by
    intro v hv s hs
    obtain ⟨p,hp,rfl⟩ := c.mem_pivots.mp hv
    obtain ⟨T,hT,rfl⟩ := c.mem_sizes.mp hs
    have hpT := c.partners p hp T hT
    by_cases h : ∃ F : Form ℝ, Supports p T F ∧ F.noLine
    · obtain ⟨F,hF,hl⟩ := h
      exact Or.inr (Or.inl ⟨(zeroSet S F).card,Int.ofNat_lt.mpr (hF.card_lt hp hpT),
        c.cubic hF.1 hl (ht p hp T hT F hF hl)⟩)
    · rcases hc p hp T hT (fun F hF hl => h ⟨F,hF,hl⟩) with hlines | hconic
      · have := hlines.card_le (show 2 ≤ S.card by omega)
          (hpT.trans (Finset.erase_subset _ _))
        exact Or.inl (by omega)
      · exact Or.inr (Or.inr hconic)

theorem tail (hv : Violates S) (hn : 809 ≤ S.card)
    (hb : c.Budget) (ht : c.Tested) (hc : c.Classified) :
    OrchardRange.TailInput S.card :=
  (c.cover hv (by omega) hb ht hc).tail (by omega)

/-- Conditional on a verified system, the tail contradiction has no
    abstract lengths, populations, singular counts or line parameters. -/
theorem upper (hn : 1400 ≤ S.card) (hb : c.Budget) (ht : c.Tested) (hc : c.Classified) :
    triples S ≤ formula S.card := by
  by_contra h
  exact (c.cover (not_le.mp h) (by omega) hb ht hc).exclude (by omega)

end System
end Orchard.RealRows

#print axioms Orchard.RealRows.Supports.card_lt
#print axioms Orchard.RealRows.Supports.nine
#print axioms Orchard.RealRows.TwoLines.card_le
#print axioms Orchard.RealRows.System.covers
#print axioms Orchard.RealRows.System.exterior
#print axioms Orchard.RealRows.System.cubic
#print axioms Orchard.RealRows.System.cover
#print axioms Orchard.RealRows.System.tail
#print axioms Orchard.RealRows.System.upper
