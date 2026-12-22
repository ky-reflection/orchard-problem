import Orchard.WiringReduction

/-!
# Relabelling finite runs

A relabelling only has to be bijective on the chosen cells. The two
real-valued coordinates may independently be replaced by arbitrary
strictly order-preserving coordinates on those cells.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α β : Type}
  {U : Finset α} {T : Finset β} {f : α → β}
  {X Y : β → ℝ} {x y : α → ℝ} {i j : ℕ}

structure Relabel (U : Finset α) (T : Finset β) (f : α → β) : Prop where
  inside : ∀ a ∈ U, f a ∈ T
  inject : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b
  onto : ∀ b ∈ T, ∃ a ∈ U, f a = b

def Axis (U : Finset α) (f : α → β) (X : β → ℝ) (x : α → ℝ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, x a < x b ↔ X (f a) < X (f b)

theorem Axis.neg (h : Axis U f X x) : Axis U f (-X) (-x) := by
  intro a ha b hb
  simp only [Pi.neg_apply,neg_lt_neg_iff,h _ hb _ ha]

theorem Axis.eq (h : Axis U f X x) {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    x a = x b ↔ X (f a) = X (f b) := by
  rw [le_antisymm_iff,le_antisymm_iff]
  simp only [← not_lt,h _ hb _ ha,h _ ha _ hb]

theorem axis_before (hx : Axis U f X x) (hy : Axis U f Y y)
    {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    Before x y a b ↔ Before X Y (f a) (f b) := by
  rw [Before,Before,hx.eq ha hb,hx _ ha _ hb,hy _ ha _ hb]

namespace Relabel
variable (h : Relabel U T f)
include h

theorem card : U.card = T.card := by
  refine card_bij (fun a _ => f a) h.inside h.inject ?_
  intro b hb
  obtain ⟨a,ha,e⟩ := h.onto b hb
  exact ⟨a,ha,e⟩

theorem filter_card {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (he : ∀ a ∈ U, P a ↔ Q (f a)) :
    (U.filter P).card = (T.filter Q).card := by
  refine card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.inside _ ha,(he _ ha).mp hp⟩
  · exact fun _ ha _ hb => h.inject _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  intro b hb
  obtain ⟨hb,hp⟩ := mem_filter.mp hb
  obtain ⟨a,ha,rfl⟩ := h.onto _ hb
  exact ⟨a,mem_filter.mpr ⟨ha,(he _ ha).mpr hp⟩,rfl⟩

theorem rank_eq (hx : Axis U f X x) (hy : Axis U f Y y) {a : α} (ha : a ∈ U) :
    rank U x y a = rank T X Y (f a) :=
  h.filter_card fun _ hb => axis_before hx hy hb ha

theorem needs_eq (hx : Axis U f X x) (hy : Axis U f Y y) :
    (needs U x y).card = (needs T X Y).card := by
  apply h.filter_card
  intro a ha
  rw [h.rank_eq hx hy ha,h.rank_eq hy hx ha]

theorem inversion_eq (hx : Axis U f X x) (hy : Axis U f Y y) :
    ∑ a ∈ U, (inversions U x y a).card = ∑ a ∈ T, (inversions T X Y a).card := by
  refine sum_bij (fun a _ => f a) h.inside h.inject ?_ ?_
  · intro b hb
    obtain ⟨a,ha,e⟩ := h.onto b hb
    exact ⟨a,ha,e⟩
  intro a ha
  apply h.filter_card
  intro b hb
  rw [before_xor,before_xor,axis_before hx hy hb ha,axis_before hy hx hb ha]

variable [DecidableEq α] [DecidableEq β]
  {R G : α → α → Prop} {R₀ R₁ G₀ : β → β → Prop} {B : Finset β}

theorem reversal (hr : Reversal T B R₀ R₁ G₀)
    (hg : ∀ a ∈ U, ∀ b ∈ U, G a b ↔ G₀ (f a) (f b))
    (hs : ∀ a ∈ U, ∀ b ∈ U, R a b ↔ R₀ (f a) (f b)) :
    ∃ A : Finset α, A.card = B.card ∧ Reversal U A R (fun a b => R₁ (f a) (f b)) G := by
  let A := U.filter fun a => f a ∈ B
  have hm {a : α} (ha : a ∈ U) : a ∈ A ↔ f a ∈ B := by simp [A,ha]
  refine ⟨A,?_,filter_subset _ _,?_,?_,?_⟩
  · have hB : T.filter (· ∈ B) = B := by
      ext b
      exact mem_filter.trans ⟨And.right,fun e => ⟨hr.subset e,e⟩⟩
    simpa only [hB] using h.filter_card (P := fun a => f a ∈ B) (Q := fun b => b ∈ B)
      (fun _ _ => Iff.rfl)
  · intro a ha b hb c hc
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
    rw [hs _ hc _ ha,hs _ hc _ hb]
    exact hr.interval _ ha' _ hb' _ (mem_sdiff.mpr ⟨h.inside _ hc,mt (hm hc).mpr hc'⟩)
  · intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    rw [hs _ ha _ hb,hg _ hb _ ha]
    exact hr.decreasing _ ha' _ hb'
  intro a ha b hb
  rw [hr.update _ (h.inside _ ha) _ (h.inside _ hb)]
  simp only [hm ha,hm hb,hs _ ha _ hb,hs _ hb _ ha]

theorem sortable (hr : Sortable T G₀ R₀ i j)
    (hg : ∀ a ∈ U, ∀ b ∈ U, G a b ↔ G₀ (f a) (f b))
    (hs : ∀ a ∈ U, ∀ b ∈ U, R a b ↔ R₀ (f a) (f b)) :
    Sortable U G R i j := by
  induction hr generalizing R with
  | done he =>
    exact .done fun _ ha _ hb => (hs _ ha _ hb).trans
      ((he _ (h.inside _ ha) _ (h.inside _ hb)).trans (hg _ ha _ hb).symm)
  | pair hc hr _ ih =>
    obtain ⟨_,he,hrev⟩ := h.reversal hr hg hs
    exact .pair (he.trans hc) hrev (ih fun _ _ _ _ => Iff.rfl)
  | triple hc hr _ ih =>
    obtain ⟨_,he,hrev⟩ := h.reversal hr hg hs
    exact .triple (he.trans hc) hrev (ih fun _ _ _ _ => Iff.rfl)

theorem run (hx : Axis U f X x) (hy : Axis U f Y y) (hr : Run T X Y i j) :
    Run U x y i j := by
  have hn := h.needs_eq hx hy
  refine ⟨by rw [hn]; exact hr.parity,?_,?_⟩
  · rw [h.inversion_eq hx hy,hn]
    exact hr.total
  rw [hn]
  exact h.sortable hr.moves (fun _ ha _ hb => axis_before hy hx ha hb)
    (fun _ ha _ hb => axis_before hx hy ha hb)

theorem two_runs (hx : Axis U f X x) (hy : Axis U f Y y) (hr : TwoRuns T X Y i) :
    TwoRuns U x y i := by
  obtain ⟨a,b,c,d,he,hc,ht,hn,h₁,h₂⟩ := hr
  refine ⟨a,b,c,d,he,hc,ht,?_,h.run hx hy h₁,h.run hx.neg hy h₂⟩
  rwa [h.needs_eq hx hy,h.needs_eq hx.neg hy,h.card]

end Relabel
end Orchard.Wiring

#print axioms Orchard.Wiring.Relabel.sortable
#print axioms Orchard.Wiring.Relabel.two_runs
