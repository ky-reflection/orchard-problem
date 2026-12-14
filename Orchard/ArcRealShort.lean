import Orchard.ArcRealMarked
import Orchard.ArcShort
import Orchard.CubicUpper

/-!
# Short arcs for labelled real configurations in the checked range

Only a geometric projection certificate for the finite case is
required. The original cut, matching and degree data, the generated
group, and the character and interval estimates are derived.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open OrchardFibre Restoration

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S W : Finset Point} {w : OrchardFibre.Frame} {κ p : G} {g : Point → G} {A : Finset G}

/-- The five-step projection input concerns the real exact triples,
with two points among the retained originals in one closed coset. -/
def ArcProjection (w : Frame) (S W : Finset Point) (κ : G) (g : Point → G) : Prop :=
  ∀ C : Finset G, CompletionClosed κ C → (W.image g \ C).card ≤ 1 →
    59 ≤ (W.image g ∩ C).card →
    w.Projection C.card (twos S (retained W g C)).card

theorem finite_arc_core (H : AddSubgroup G) [Fintype H] (A : Finset G) (p : G)
    (hc : κ-(p+p)-p ∈ H) :
    ∃ C : Finset G, C.card = Fintype.card H ∧ CompletionClosed κ C ∧
      A ∩ C = arcCore A H p ∧ A \ C = A \ arcCore A H p := by
  let f : H → G := fun x => (x : G)+p
  let C := univ.image f
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (add_right_cancel he)
  have he (x : G) : x ∈ C ↔ x-p ∈ H := by
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      unfold f
      rw [add_sub_cancel_right]
      exact y.property
    · intro hx
      exact mem_image.mpr ⟨⟨x-p,hx⟩,mem_univ _,sub_add_cancel _ _⟩
  have hA : A ∩ C = arcCore A H p := by ext; rw [mem_inter, mem_arcCore, he]
  refine ⟨C, by rw [show C = univ.image f by rfl, card_image_of_injective _ hi, card_univ],
    ?_,hA,?_⟩
  · exact fun x hx y hy => (he _).mpr (coset_completion hc ((he _).mp hx) ((he _).mp hy))
  · rw [← hA,sdiff_inter_self_left]

theorem GroupModel.arc_marked (h : GroupModel W κ g) (hs : W ⊆ S) (hv : Violates S)
    (hn : w.n = S.card) (hm : w.m = W.card) (hw : w.Ready)
    (hp : ArcProjection w S W κ g) (p : G) :
    ArcMarked w κ (W.image g) p (arcGroup w κ (W.image g) p) := by
  intro F
  have hb := h.arc_budget hs hv hn hm
  have ht := pivots_subset_arcCore w κ (W.image g) p
  obtain ⟨C,hc,hcl,he,he'⟩ := finite_arc_core _ (W.image g) p (hb.core_closed hw ht)
  have ho : (W.image g \ C).card ≤ 1 := by rw [he']; exact hb.core_outside hw ht
  have hu : 59 ≤ (W.image g ∩ C).card := by
    have hh := card_sdiff_add_card_inter (W.image g) C
    rw [h.card_labels] at hh
    have := hw.2.1
    omega
  have hh := h.frame_marked hs hv hn hm hcl ho (hp C hcl ho hu)
  rw [he', hc, he] at hh
  exact ⟨_,hh⟩

/-- All light pivots are included, with a nonconstant argument in an
interval of length strictly less than pi. -/
def HasShortArc (w : Frame) (κ : G) (A : Finset G) : Prop :=
  let X := arcPivots w κ A
  ∃ p ∈ X, ∃ (f : G → ℂ) (τ : ℂ),
    let U := arcCore A (arcGroup w κ A p) p
    ArcLabel κ U X w.r f τ ∧
    ∃ a ∈ X, ∃ b ∈ X, arcArg U f τ a < arcArg U f τ b ∧
      arcArg U f τ b - arcArg U f τ a < Real.pi ∧
      ∀ x ∈ X, arcArg U f τ a ≤ arcArg U f τ x ∧ arcArg U f τ x ≤ arcArg U f τ b

theorem GroupModel.short_arc (h : GroupModel W κ g) (hs : W ⊆ S) (hv : Violates S)
    (hn : w.n = S.card) (hm : w.m = W.card) (hw : w.Ready)
    (hp : ArcProjection w S W κ g) : HasShortArc w κ (W.image g) := by
  let X := arcPivots w κ (W.image g)
  have hb := h.arc_budget hs hv hn hm
  obtain ⟨p,hp'⟩ := hb.pivot_exists hw
  have hmark := h.arc_marked hs hv hn hm hw hp p
  obtain ⟨f,τ,hl⟩ := hb.character hw hp' hmark
  let U := arcCore (W.image g) (arcGroup w κ (W.image g) p) p
  let arg := arcArg U f τ
  obtain ⟨a,ha,hmin⟩ := exists_min_image X arg ⟨p,hp'⟩
  obtain ⟨b,hb',hmax⟩ := exists_max_image X arg ⟨p,hp'⟩
  have hdist : |arg b - arg a| < Real.pi :=
    hb.short hw (pivots_subset_arcCore w κ (W.image g) p) hl hb' ha
  refine ⟨p,hp',f,τ,hl,a,ha,b,hb',?_,(abs_lt.mp hdist).2,
    fun x hx => ⟨hmin x hx,hmax x hx⟩⟩
  obtain ⟨x,hx,y,hy,hne⟩ := hl.args_ne hw.2.2.2.2.1
  change arg a < arg b
  by_contra! hba
  exact hne (le_antisymm ((hmax _ hx).trans (hba.trans (hmin _ hy)))
    ((hmax _ hy).trans (hba.trans (hmin _ hx))))

theorem arc_range_valid {n m : ℤ} (hl : 75 ≤ n) (hu : n ≤ 89)
    (ha : start n ≤ m) (hb : m ≤ top n) : (frame n m).valid = true := by
  by_cases hn : 80 ≤ n
  · have he : start n = last n+1 := by unfold start; split_ifs <;> omega
    exact certified hn hu (by omega) hb
  exact List.all_eq_true.mp (List.all_eq_true.mp early n (OrchardDeepCut.belongs hl (by omega)))
    m (OrchardDeepCut.belongs ha hb)

namespace ProjectiveCubic
open RealRows

theorem short_arc {C : Curve} (o : Pt C) (hv : Violates S)
    (hl : 75 ≤ S.card) (hu : S.card ≤ 89)
    (ha : start S.card ≤ (smoothSet S C.F).card) (hb : (smoothSet S C.F).card ≤ top S.card) :
    letI := asGroup o (medial C)
    let w := frame S.card (smoothSet S C.F).card
    ArcProjection w S (smoothSet S C.F) (star o o) (label o) →
      HasShortArc w (star o o) ((smoothSet S C.F).image (label o)) := by
  let _ := asGroup o (medial C)
  intro w hp
  have hw : w.valid = true := arc_range_valid (by omega) (by omega) ha hb
  exact (group_model o (medial C) S).short_arc (smoothSet_subset S C.F) hv rfl rfl
    (w.ready (Bool.and_eq_true_iff.mp hw).1) hp

end ProjectiveCubic
end Orchard

#print axioms Orchard.finite_arc_core
#print axioms Orchard.GroupModel.arc_marked
#print axioms Orchard.GroupModel.short_arc
#print axioms Orchard.arc_range_valid
#print axioms Orchard.ProjectiveCubic.short_arc
