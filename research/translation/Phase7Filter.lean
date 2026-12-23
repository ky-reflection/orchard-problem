import research.translation.Phase7Supply
import research.translation.Phase7BadDegree
import research.translation.Phase7WindowCount
import research.translation.Phase7Dominant
import research.translation.CPrune

/-!
# Good-Point Triple Filtering, Max-Degree-2 Path Subcover, and Global Loss Bounds (Phase 7.1B, Section 3.4)

Combines:
1. A self-contained max-degree-2 minimal path subcover (`μ = 2`) valid for any
   unmodified `c : ArrangementRuns S` satisfying `Input S c` (using `hc.spans`
   and `hc.witnessed`, with zero edits to `Orchard/` or `TheoremCTail.lean`).
2. `Phase7WindowCount.badIndices_card_le` and `family_inter_sum_le` (`μ = 2`)
   together with `Phase7BadDegree.badSet_card_bound` to bound ordered-pair loss
   at arbitrary length scale `t > 0` and defect threshold `Δ`.
3. Parameterized `GoodClean S t Δ B`, `GoodCoordinated S t Δ`, and the direct
   concurrent bridge `goodCoordinated_concurrent_live` into `Phase7Dominant`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC
open ProjectiveCubic

/-! ### Part 1: Max-degree-2 minimal path subcover (`μ = 2`) -/

section PathSubcover

variable {α : Type*} {Adj : α → α → Prop}

/-- A simple path of length `m` in the graph `Adj`. -/
structure SimplePath (Adj : α → α → Prop) (m : ℕ) (f : ℕ → α) : Prop where
  step : ∀ i, i + 1 < m → Adj (f i) (f (i + 1))
  inj : ∀ i j, i < m → j < m → i ≠ j → f i ≠ f j

/-- A simple walk of `L` steps (`L + 1` vertices `w 0, ..., w L`) starting at `z`. -/
private structure WalkFrom (Adj : α → α → Prop) (z : α) (L : ℕ) (w : ℕ → α) : Prop where
  start : w 0 = z
  step : ∀ k, k < L → Adj (w k) (w (k + 1))
  inj : ∀ j k, j ≤ L → k ≤ L → j ≠ k → w j ≠ w k

private theorem exists_two_adj
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    (z : α) : ∃ u₁ u₂ : α, ∀ u, Adj z u → u = u₁ ∨ u = u₂ := by
  by_cases h1 : ∃ u₁, Adj z u₁
  · obtain ⟨u₁, hu₁⟩ := h1
    by_cases h2 : ∃ u₂, Adj z u₂ ∧ u₂ ≠ u₁
    · obtain ⟨u₂, hu₂, hne⟩ := h2
      refine ⟨u₁, u₂, fun u hu => ?_⟩
      rcases hdeg z u₁ u₂ u hu₁ hu₂ hu with h | h | h
      · exact (hne h.symm).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine ⟨u₁, u₁, fun u hu => Or.inl ?_⟩
      by_contra hne
      exact h2 ⟨u, hu, hne⟩
  · refine ⟨z, z, fun u hu => (h1 ⟨u, hu⟩).elim⟩

private theorem walk_unique
    (hsym : ∀ x y, Adj x y → Adj y x)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {z : α} {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → α}
    (hw₁ : WalkFrom Adj z L₁ w₁) (hw₂ : WalkFrom Adj z L₂ w₂) (heq1 : w₁ 1 = w₂ 1) :
    ∀ k, k ≤ L₁ → k ≤ L₂ → w₁ k = w₂ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk₁ hk₂
    match k with
    | 0 => rw [hw₁.start, hw₂.start]
    | 1 => exact heq1
    | n + 2 =>
      have hn : w₁ n = w₂ n := ih n (by omega) (by omega) (by omega)
      have hn1 : w₁ (n + 1) = w₂ (n + 1) := ih (n + 1) (by omega) (by omega) (by omega)
      have ha0 : Adj (w₁ (n + 1)) (w₁ n) := hsym _ _ (hw₁.step n (by omega))
      have ha1 : Adj (w₁ (n + 1)) (w₁ (n + 2)) := hw₁.step (n + 1) (by omega)
      have ha2 : Adj (w₁ (n + 1)) (w₂ (n + 2)) := hn1 ▸ hw₂.step (n + 1) (by omega)
      rcases hdeg _ _ _ _ ha0 ha1 ha2 with e | e | e
      · exact (hw₁.inj n (n + 2) (by omega) hk₁ (by omega) e).elim
      · exact (hw₂.inj n (n + 2) (by omega) hk₂ (by omega) (hn.symm.trans e)).elim
      · exact e

private def dirLen (L : ℕ) (w : ℕ → α) (u : α) : ℕ :=
  if 1 ≤ L ∧ w 1 = u then L else 0

private theorem forward_walk {m i : ℕ} {f : ℕ → α} (hp : SimplePath Adj m f)
    (hi : i < m) : WalkFrom Adj (f i) (m - 1 - i) (fun k => f (i + k)) where
  start := by simp
  step k hk := hp.step (i + k) (by omega)
  inj j k hj hk hne := hp.inj (i + j) (i + k) (by omega) (by omega) (by omega)

private theorem backward_walk (hsym : ∀ x y, Adj x y → Adj y x)
    {m i : ℕ} {f : ℕ → α} (hp : SimplePath Adj m f) (hi : i < m) :
    WalkFrom Adj (f i) i (fun k => f (i - k)) where
  start := by simp
  step k hk := by
    have hstep := hp.step (i - (k + 1)) (by omega)
    rw [show i - (k + 1) + 1 = i - k by omega] at hstep
    exact hsym _ _ hstep
  inj j k hj hk hne := hp.inj (i - j) (i - k) (by omega) (by omega) (by omega)

private theorem walk_mem_of_dirLen_le
    (hsym : ∀ x y, Adj x y → Adj y x)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {z u : α} {L : ℕ} {w : ℕ → α} (hw : WalkFrom Adj z L w) (hL : 1 ≤ L) (hw1 : w 1 = u)
    {m i : ℕ} {f : ℕ → α} (hp : SimplePath Adj m f) (hi : i < m) (hfz : f i = z)
    (hle : L ≤ max (dirLen (m - 1 - i) (fun k => f (i + k)) u)
      (dirLen i (fun k => f (i - k)) u)) :
    ∀ k ≤ L, w k ∈ (range m).image f := by
  have hfw : WalkFrom Adj z (m - 1 - i) (fun k => f (i + k)) := hfz ▸ forward_walk hp hi
  have hbw : WalkFrom Adj z i (fun k => f (i - k)) := hfz ▸ backward_walk hsym hp hi
  intro k hk
  rcases le_max_iff.mp hle with hf | hb
  · unfold dirLen at hf
    split_ifs at hf with hcond
    · have heq := walk_unique hsym hdeg hw hfw (hw1.trans hcond.2.symm) k hk (by omega)
      rw [heq]
      exact mem_image_of_mem f (mem_range.mpr (by omega))
    · omega
  · unfold dirLen at hb
    split_ifs at hb with hcond
    · have heq := walk_unique hsym hdeg hw hbw (hw1.trans hcond.2.symm) k hk (by omega)
      rw [heq]
      exact mem_image_of_mem f (mem_range.mpr (by omega))
    · omega

private theorem path_subset_of_dir_le
    (hsym : ∀ x y, Adj x y → Adj y x)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {z u₁ u₂ : α} (hu : ∀ u, Adj z u → u = u₁ ∨ u = u₂)
    {ms m₁ m₂ is i₁ i₂ : ℕ} {fs f₁ f₂ : ℕ → α}
    (hps : SimplePath Adj ms fs) (hp₁ : SimplePath Adj m₁ f₁) (hp₂ : SimplePath Adj m₂ f₂)
    (his : is < ms) (hi₁ : i₁ < m₁) (hi₂ : i₂ < m₂)
    (hzs : fs is = z) (hz₁ : f₁ i₁ = z) (hz₂ : f₂ i₂ = z)
    (ha : max (dirLen (ms - 1 - is) (fun k => fs (is + k)) u₁)
              (dirLen is (fun k => fs (is - k)) u₁) ≤
          max (dirLen (m₁ - 1 - i₁) (fun k => f₁ (i₁ + k)) u₁)
              (dirLen i₁ (fun k => f₁ (i₁ - k)) u₁))
    (hb : max (dirLen (ms - 1 - is) (fun k => fs (is + k)) u₂)
              (dirLen is (fun k => fs (is - k)) u₂) ≤
          max (dirLen (m₂ - 1 - i₂) (fun k => f₂ (i₂ + k)) u₂)
              (dirLen i₂ (fun k => f₂ (i₂ - k)) u₂)) :
    (range ms).image fs ⊆ (range m₁).image f₁ ∪ (range m₂).image f₂ := by
  have hfw : WalkFrom Adj z (ms - 1 - is) (fun k => fs (is + k)) := hzs ▸ forward_walk hps his
  have hbw : WalkFrom Adj z is (fun k => fs (is - k)) := hzs ▸ backward_walk hsym hps his
  have hbranch {L : ℕ} {w : ℕ → α} (hw : WalkFrom Adj z L w)
      (h1 : dirLen L w u₁ ≤ max (dirLen (m₁ - 1 - i₁) (fun k => f₁ (i₁ + k)) u₁)
        (dirLen i₁ (fun k => f₁ (i₁ - k)) u₁))
      (h2 : dirLen L w u₂ ≤ max (dirLen (m₂ - 1 - i₂) (fun k => f₂ (i₂ + k)) u₂)
        (dirLen i₂ (fun k => f₂ (i₂ - k)) u₂)) :
      ∀ k ≤ L, w k ∈ (range m₁).image f₁ ∪ (range m₂).image f₂ := by
    intro k hk
    by_cases hL : L = 0
    · subst hL
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hw.start, ← hz₁]
      exact mem_union_left _ (mem_image_of_mem f₁ (mem_range.mpr hi₁))
    · have hL1 : 1 ≤ L := by omega
      have hadj : Adj z (w 1) := hw.start ▸ hw.step 0 (by omega)
      rcases hu (w 1) hadj with hw1 | hw2
      · have hle : L ≤ max (dirLen (m₁ - 1 - i₁) (fun k => f₁ (i₁ + k)) u₁)
            (dirLen i₁ (fun k => f₁ (i₁ - k)) u₁) := by
          simpa [dirLen, hL1, hw1] using h1
        exact mem_union_left _ (walk_mem_of_dirLen_le hsym hdeg hw hL1 hw1 hp₁ hi₁ hz₁ hle k hk)
      · have hle : L ≤ max (dirLen (m₂ - 1 - i₂) (fun k => f₂ (i₂ + k)) u₂)
            (dirLen i₂ (fun k => f₂ (i₂ - k)) u₂) := by
          simpa [dirLen, hL1, hw2] using h2
        exact mem_union_right _ (walk_mem_of_dirLen_le hsym hdeg hw hL1 hw2 hp₂ hi₂ hz₂ hle k hk)
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have hjm : j < ms := mem_range.mp hj
  rcases le_total is j with hij | hji
  · have hmem := hbranch hfw ((le_max_left _ _).trans ha) ((le_max_left _ _).trans hb)
      (j - is) (by omega)
    rwa [Nat.add_sub_of_le hij] at hmem
  · have hmem := hbranch hbw ((le_max_right _ _).trans ha) ((le_max_right _ _).trans hb)
      (is - j) (by omega)
    rwa [Nat.sub_sub_self hji] at hmem

/-- Among any three simple paths through a common vertex `z` in a max-degree-2
graph, one is covered by the union of the other two. -/
theorem three_paths_cover
    (hsym : ∀ x y, Adj x y → Adj y x)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {z : α} {m₁ m₂ m₃ : ℕ} {f₁ f₂ f₃ : ℕ → α}
    (hp₁ : SimplePath Adj m₁ f₁) (hp₂ : SimplePath Adj m₂ f₂) (hp₃ : SimplePath Adj m₃ f₃)
    (hz₁ : z ∈ (range m₁).image f₁) (hz₂ : z ∈ (range m₂).image f₂)
    (hz₃ : z ∈ (range m₃).image f₃) :
    (range m₁).image f₁ ⊆ (range m₂).image f₂ ∪ (range m₃).image f₃ ∨
    (range m₂).image f₂ ⊆ (range m₁).image f₁ ∪ (range m₃).image f₃ ∨
    (range m₃).image f₃ ⊆ (range m₁).image f₁ ∪ (range m₂).image f₂ := by
  obtain ⟨i₁, hi₁, hfz₁⟩ := mem_image.mp hz₁
  obtain ⟨i₂, hi₂, hfz₂⟩ := mem_image.mp hz₂
  obtain ⟨i₃, hi₃, hfz₃⟩ := mem_image.mp hz₃
  have hi₁' : i₁ < m₁ := mem_range.mp hi₁
  have hi₂' : i₂ < m₂ := mem_range.mp hi₂
  have hi₃' : i₃ < m₃ := mem_range.mp hi₃
  obtain ⟨u₁, u₂, hu⟩ := exists_two_adj hdeg z
  let a₁ := max (dirLen (m₁ - 1 - i₁) (fun k => f₁ (i₁ + k)) u₁) (dirLen i₁ (fun k => f₁ (i₁ - k)) u₁)
  let a₂ := max (dirLen (m₂ - 1 - i₂) (fun k => f₂ (i₂ + k)) u₁) (dirLen i₂ (fun k => f₂ (i₂ - k)) u₁)
  let a₃ := max (dirLen (m₃ - 1 - i₃) (fun k => f₃ (i₃ + k)) u₁) (dirLen i₃ (fun k => f₃ (i₃ - k)) u₁)
  let b₁ := max (dirLen (m₁ - 1 - i₁) (fun k => f₁ (i₁ + k)) u₂) (dirLen i₁ (fun k => f₁ (i₁ - k)) u₂)
  let b₂ := max (dirLen (m₂ - 1 - i₂) (fun k => f₂ (i₂ + k)) u₂) (dirLen i₂ (fun k => f₂ (i₂ - k)) u₂)
  let b₃ := max (dirLen (m₃ - 1 - i₃) (fun k => f₃ (i₃ + k)) u₂) (dirLen i₃ (fun k => f₃ (i₃ - k)) u₂)
  have hcase :
      (a₁ ≤ a₂ ∧ b₁ ≤ b₃) ∨ (a₁ ≤ a₃ ∧ b₁ ≤ b₂) ∨
      (a₂ ≤ a₁ ∧ b₂ ≤ b₃) ∨ (a₂ ≤ a₃ ∧ b₂ ≤ b₁) ∨
      (a₃ ≤ a₁ ∧ b₃ ≤ b₂) ∨ (a₃ ≤ a₂ ∧ b₃ ≤ b₁) := by
    omega
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl (path_subset_of_dir_le hsym hdeg hu hp₁ hp₂ hp₃ hi₁' hi₂' hi₃' hfz₁ hfz₂ hfz₃ ha hb)
  · refine Or.inl ?_
    rw [union_comm]
    exact path_subset_of_dir_le hsym hdeg hu hp₁ hp₃ hp₂ hi₁' hi₃' hi₂' hfz₁ hfz₃ hfz₂ ha hb
  · exact Or.inr (Or.inl (path_subset_of_dir_le hsym hdeg hu hp₂ hp₁ hp₃ hi₂' hi₁' hi₃' hfz₂ hfz₁ hfz₃ ha hb))
  · refine Or.inr (Or.inl ?_)
    rw [union_comm]
    exact path_subset_of_dir_le hsym hdeg hu hp₂ hp₃ hp₁ hi₂' hi₃' hi₁' hfz₂ hfz₃ hfz₁ ha hb
  · exact Or.inr (Or.inr (path_subset_of_dir_le hsym hdeg hu hp₃ hp₁ hp₂ hi₃' hi₁' hi₂' hfz₃ hfz₁ hfz₂ ha hb))
  · refine Or.inr (Or.inr ?_)
    rw [union_comm]
    exact path_subset_of_dir_le hsym hdeg hu hp₃ hp₂ hp₁ hi₃' hi₂' hi₁' hfz₃ hfz₂ hfz₁ ha hb

/-- Any finite family of simple paths in a max-degree-2 graph admits a subcover
with the exact same union and pointwise vertex multiplicity at most `2`. -/
theorem minimal_path_subcover {ι : Type*}
    (hsym : ∀ x y, Adj x y → Adj y x)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    (W : Finset ι) (m : ι → ℕ) (f : ι → ℕ → α)
    (hpath : ∀ i ∈ W, SimplePath Adj (m i) (f i)) :
    ∃ W' ⊆ W,
      W'.biUnion (fun i => (range (m i)).image (f i)) =
        W.biUnion (fun i => (range (m i)).image (f i)) ∧
      ∀ z : α, (W'.filter fun i => z ∈ (range (m i)).image (f i)).card ≤ 2 := by
  let V : ι → Finset α := fun i => (range (m i)).image (f i)
  let Cov := W.powerset.filter fun R => R.biUnion V = W.biUnion V
  have hWcov : W ∈ Cov := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, rfl⟩
  obtain ⟨W', hW'mem, hmin⟩ := exists_min_image Cov card ⟨W, hWcov⟩
  obtain ⟨hW'pow, hW'eq⟩ := mem_filter.mp hW'mem
  have hW'sub : W' ⊆ W := mem_powerset.mp hW'pow
  refine ⟨W', hW'sub, hW'eq, fun z => ?_⟩
  by_contra! hbig
  let F := W'.filter fun i => z ∈ V i
  change 2 < F.card at hbig
  obtain ⟨i₁, hi₁⟩ := card_pos.mp (by omega : 0 < F.card)
  obtain ⟨i₂, hi₂⟩ := card_pos.mp (show 0 < (F.erase i₁).card by
    rw [card_erase_of_mem hi₁]; omega)
  obtain ⟨i₃, hi₃⟩ := card_pos.mp (show 0 < ((F.erase i₁).erase i₂).card by
    rw [card_erase_of_mem hi₂, card_erase_of_mem hi₁]; omega)
  obtain ⟨h32, hi₃'⟩ := mem_erase.mp hi₃
  obtain ⟨h31, hi₃F⟩ := mem_erase.mp hi₃'
  obtain ⟨h21, hi₂F⟩ := mem_erase.mp hi₂
  obtain ⟨hi₁W', hz₁⟩ := mem_filter.mp hi₁
  obtain ⟨hi₂W', hz₂⟩ := mem_filter.mp hi₂F
  obtain ⟨hi₃W', hz₃⟩ := mem_filter.mp hi₃F
  have redundant (i j k : ι) (hiW' : i ∈ W') (hjW' : j ∈ W') (hkW' : k ∈ W')
      (hji : j ≠ i) (hki : k ≠ i) (hcov : V i ⊆ V j ∪ V k) : False := by
    have heq : (W'.erase i).biUnion V = W.biUnion V := by
      rw [← hW'eq]
      apply Subset.antisymm
      · exact biUnion_subset_biUnion_of_subset_left V (erase_subset i W')
      · intro x hx
        obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
        by_cases hri : r = i
        · subst hri
          rcases mem_union.mp (hcov hxr) with hxj | hxk
          · exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hjW'⟩, hxj⟩
          · exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨hki, hkW'⟩, hxk⟩
        · exact mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨hri, hr⟩, hxr⟩
    have hmem : W'.erase i ∈ Cov :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i W').trans hW'sub), heq⟩
    have hle := hmin (W'.erase i) hmem
    have hlt := card_erase_lt_of_mem hiW'
    omega
  rcases three_paths_cover hsym hdeg (hpath i₁ (hW'sub hi₁W')) (hpath i₂ (hW'sub hi₂W'))
      (hpath i₃ (hW'sub hi₃W')) hz₁ hz₂ hz₃ with h | h | h
  · exact redundant i₁ i₂ i₃ hi₁W' hi₂W' hi₃W' h21 h31 h
  · exact redundant i₂ i₁ i₃ hi₂W' hi₁W' hi₃W' h21.symm h32 h
  · exact redundant i₃ i₁ i₂ hi₃W' hi₁W' hi₂W' h31.symm h32.symm h

end PathSubcover

/-! ### Part 2: Parameterized Filtering Pipeline & Loss Bounds -/

section Filtering

variable {S : Finset Point} {x y z p q r : Point} {t Δ B m : ℕ}

/-- Parameterized analogue of `CPrune.RichPair` with minimum trace size `m` and cap `B`. -/
def RichPairAt (S : Finset Point) (m B : ℕ) (x y : Point) : Prop :=
  ∃ X, Support S X ∧ m ≤ X.card ∧ X.card ≤ B ∧ x ∈ X ∧ y ∈ X

/-- Parameterized analogue of `CPrune.ShortSupports`. -/
def ShortSupportsAt (S : Finset Point) (B : ℕ) : Prop :=
  ∀ X, Support S X → X.card ≤ B

theorem ShortSupports.at (h : ShortSupports S) : ShortSupportsAt S (203 * budget S) := h

/-- Filtered interior witness at length threshold `t + 3` and defect bound `Δ`. -/
structure GoodInterior (S : Finset Point) (t Δ : ℕ) (x y z : Point) where
  d : Run
  i : ℕ
  valid : d.Valid S x
  traced : d.Traced S x
  long : t + 3 ≤ d.m
  prev : 0 < i
  next : i + 1 < d.m
  left : d.q i = y
  right : d.r i = z
  low : defectDegree S y ≤ Δ
  window : Pencil.GoodWindow S t Δ d i

theorem GoodInterior.reg (w : GoodInterior S t Δ x y z) : Regular S x y z := by
  have e := w.valid.central w.i (Nat.lt_of_succ_lt w.next)
  rwa [w.left, w.right] at e

theorem GoodInterior.reduce (w : GoodInterior S t Δ x y z) (hs : ShortSupportsAt S B)
    (a : ¬ RichPairAt S (t + 3) B x y) (b : ¬ RichPairAt S (t + 3) B x z)
    (c : ¬ RichPairAt S (t + 3) B y z) :
    TwoLines w.d.partners := by
  have hy : y ∈ w.d.partners := by
    have ht := Run.q_mem (d := w.d) (Nat.lt_of_succ_lt w.next)
    rwa [w.left] at ht
  have hz : z ∈ w.d.partners := by
    have ht := Run.r_mem (d := w.d) (Nat.lt_of_succ_lt w.next)
    rwa [w.right] at ht
  have pay (X : Finset Point) (h : Support S X) (hc : w.d.m ≤ X.card)
      (p q : Point) (hp : p ∈ X) (hq : q ∈ X) : RichPairAt S (t + 3) B p q :=
    ⟨X, h, w.long.trans hc, hs X h, hp, hq⟩
  rcases w.valid.path.classify with ⟨F, hF, hl⟩ | ht | ⟨Q, hl, _, _, ht⟩ | ⟨Q, hl, hx, l, hil, hr, ht, _⟩
  · have he := hF.card_lt w.reg.p_mem w.valid.path.subset
    rw [w.valid.card] at he
    exact (a (pay _ (Or.inl ⟨⟨F, hF.1, hl⟩, rfl⟩) (by change w.d.m ≤ (zeroSet S F).card; omega)
      _ _ (mem_zeroSet.mpr ⟨w.reg.p_mem, hF.2.1⟩)
      (mem_zeroSet.mpr ⟨w.reg.q_mem, hF.2.2 _ hy⟩))).elim
  · exact ht
  · have he := card_le_card ht
    rw [w.valid.card] at he
    exact (c (pay (Q.trace S) (Or.inr ⟨Q, hl, rfl⟩) (by omega) _ _ (ht hy) (ht hz))).elim
  · have hh : (w.d.partners \ Q.trace S).card ≤ (Q.trace S).card := by
      apply mate_bound (S := S) x
      intro p hp
      obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
      obtain ⟨q, hq, r⟩ := w.valid.pairs p hp
      have pl := (ht _ hp).resolve_right (fun onQ => hn (Quad.mem_trace.mpr ⟨r.q_mem, onQ⟩))
      have ql := r.swap.swap_last.avoids hil (by omega) pl
      exact ⟨q, Quad.mem_trace.mpr ⟨r.r_mem, (ht _ hq).resolve_left ql⟩, r⟩
    have hi := card_sdiff_add_card_inter w.d.partners (Q.trace S)
    rw [w.valid.card] at hi
    have hj := card_le_card (inter_subset_right (s₁ := w.d.partners) (s₂ := Q.trace S))
    have hb := pay (Q.trace S) (Or.inr ⟨Q, hl, rfl⟩) (by omega) x
    have hxx : x ∈ Q.trace S := Quad.mem_trace.mpr ⟨w.reg.p_mem, hx⟩
    by_cases hyl : y ∈ l
    · have hzl := w.reg.swap.swap_last.avoids hil (by omega) hyl
      exact (b (hb z hxx (Quad.mem_trace.mpr ⟨w.reg.r_mem, (ht _ hz).resolve_left hzl⟩))).elim
    · exact (a (hb y hxx (Quad.mem_trace.mpr ⟨w.reg.q_mem, (ht _ hy).resolve_left hyl⟩))).elim

def GoodSeen (S : Finset Point) (t Δ : ℕ) (x y : Point) : Prop :=
  ∃ z, Nonempty (GoodInterior S t Δ x y z)

def GoodMiss (S : Finset Point) (t Δ : ℕ) (x y : Point) : Prop :=
  x ≠ y ∧ ¬ GoodSeen S t Δ x y

def GoodBad (S : Finset Point) (t Δ B : ℕ) (x y : Point) : Prop :=
  x ≠ y ∧ (¬ GoodSeen S t Δ x y ∨ RichPairAt S (t + 3) B x y)

def GoodUnsafe (S : Finset Point) (t Δ B : ℕ) (x y : Point) : Prop :=
  GoodBad S t Δ B x y ∨ GoodBad S t Δ B y x

def GoodClean (S : Finset Point) (t Δ B : ℕ) (x y z : Point) : Prop :=
  Regular S x y z ∧ ¬ GoodUnsafe S t Δ B x y ∧
    ¬ GoodUnsafe S t Δ B x z ∧ ¬ GoodUnsafe S t Δ B y z

theorem goodClean_linear (S : Finset Point) (t Δ B : ℕ) :
    linearTriple S (GoodClean S t Δ B) := by
  intro x y z h
  obtain ⟨hr, a, b, c⟩ := h
  exact ⟨hr, ⟨hr.swap, fun e => a e.symm, c, b⟩, hr.swap_last, b, a, fun e => c e.symm⟩

theorem goodClean_view (hs : ShortSupportsAt S B) (h : GoodClean S t Δ B x y z) :
    ∃ w : Sync.View S x y z,
      t + 3 ≤ w.d.m ∧ defectDegree S y ≤ Δ ∧ Pencil.GoodWindow S t Δ w.d w.i := by
  obtain ⟨hr, a, b, c⟩ := h
  have hx : GoodSeen S t Δ x y := by
    by_contra e
    exact a (.inl ⟨hr.pq, .inl e⟩)
  obtain ⟨z', ⟨w⟩⟩ := hx
  obtain rfl := w.reg.unique hr
  have hc := w.reduce hs (fun e => a (.inl ⟨hr.pq, .inr e⟩))
    (fun e => b (.inl ⟨hr.pr, .inr e⟩)) (fun e => c (.inl ⟨hr.qr, .inr e⟩))
  exact ⟨⟨w.d, w.i, w.valid, w.traced, hc, w.prev, w.next, w.left, w.right⟩,
    w.long, w.low, w.window⟩

/-- Synchronized triple where all three cyclic views have length `≥ t + 3`,
defect degree `≤ Δ`, and a `GoodWindow`. -/
def GoodCoordinated (S : Finset Point) (t Δ : ℕ) (x y z : Point) : Prop :=
  defectDegree S x ≤ Δ ∧ defectDegree S y ≤ Δ ∧ defectDegree S z ≤ Δ ∧
  ∃ (w : Sync.View S x y z) (v : Sync.View S y z x) (k : Sync.View S z x y),
    t + 3 ≤ w.d.m ∧ t + 3 ≤ v.d.m ∧ t + 3 ≤ k.d.m ∧
    Pencil.GoodWindow S t Δ w.d w.i ∧
    Pencil.GoodWindow S t Δ v.d v.i ∧
    Pencil.GoodWindow S t Δ k.d k.i ∧
    ∃ a b c, Sync.Frame S x y z a b c ∧
      Sync.Aligned w a b c ∧ Sync.Aligned v b c a ∧ Sync.Aligned k c a b ∧
      ∀ l m n, Sync.Frame S x y z l m n → l = a ∧ m = b ∧ n = c

theorem goodCoordinate {c : ArrangementRuns S} (hc : Input S c)
    (hs : ShortSupportsAt S B) (h : GoodClean S t Δ B x y z) :
    GoodCoordinated S t Δ x y z := by
  have rot (a b c') (e : GoodClean S t Δ B a b c') : GoodClean S t Δ B b c' a :=
    (goodClean_linear S t Δ B ((goodClean_linear S t Δ B e).2.1)).2.2
  obtain ⟨w, lw, hy, gw⟩ := goodClean_view hs h
  obtain ⟨v, lv, hz, gv⟩ := goodClean_view hs (rot _ _ _ h)
  obtain ⟨k, lk, hx, gk⟩ := goodClean_view hs (rot _ _ _ (rot _ _ _ h))
  exact ⟨hx, hy, hz, w, v, k, lw, lv, lk, gw, gv, gk, Sync.synchronize hc.spans w v k⟩

theorem goodCoordinate_short {c : ArrangementRuns S} (hc : Input S c)
    (hs : ShortSupports S) (h : GoodClean S t Δ (203 * budget S) x y z) :
    GoodCoordinated S t Δ x y z :=
  goodCoordinate hc hs.at h

/-! ### Part 3: Global Ordered-Pair Loss via Max-Degree-2 Subcover -/

/-- Consecutive-column adjacency around a fixed pivot `p`. -/
private def StepAdj (S : Finset Point) (p x y : Point) : Prop :=
  x ≠ y ∧ ∃ rx ry, Regular S p x rx ∧ Regular S p y ry ∧
    Orchard.Dual.IsBase S p x ry ∧ Orchard.Dual.IsBase S p y rx

private theorem stepAdj_symm : StepAdj S p x y → StepAdj S p y x := by
  rintro ⟨hne, rx, ry, hrx, hry, hbx, hby⟩
  exact ⟨hne.symm, ry, rx, hry, hrx, hby, hbx⟩

private theorem stepAdj_deg2 (hs : Orchard.Dual.Spans S) {y₁ y₂ y₃ : Point}
    (h1 : StepAdj S p x y₁) (h2 : StepAdj S p x y₂) (h3 : StepAdj S p x y₃) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  by_cases h12 : y₁ = y₂
  · exact Or.inl h12
  obtain ⟨_, rx, r₁, hrx, hr₁, hb₁, _⟩ := h1
  obtain ⟨_, _, r₂, _, hr₂, hb₂, _⟩ := h2
  obtain ⟨_, _, r₃, _, hr₃, hb₃, _⟩ := h3
  have hr12 : r₁ ≠ r₂ := fun eq =>
    h12 ((hr₁.swap_last).unique (eq ▸ hr₂.swap_last))
  rcases Orchard.Dual.IsBase.pair hs hrx hb₁ hb₂ hr12 hb₃ with e | e
  · exact Or.inr (Or.inl ((hr₁.swap_last).unique (e ▸ hr₃.swap_last)))
  · exact Or.inr (Or.inr ((hr₂.swap_last).unique (e ▸ hr₃.swap_last)))

/-- Interior `q`-points of a run `d`: `{d.q 1, ..., d.q (d.m - 2)}`. -/
private def runInterior (d : Run) : Finset Point :=
  (Ico 1 (d.m - 1)).image d.q

private theorem runInterior_eq_range (d : Run) :
    runInterior d = (range (d.m - 2)).image (fun k => d.q (1 + k)) := by
  ext y
  simp only [runInterior, mem_image, mem_Ico, mem_range]
  constructor
  · rintro ⟨i, ⟨hi1, him⟩, rfl⟩
    exact ⟨i - 1, by omega, by rw [Nat.add_sub_of_le hi1]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨1 + k, ⟨by omega, by omega⟩, rfl⟩

private theorem run_simplePath {d : Run} (hv : d.Valid S p) (htr : d.Traced S p) :
    SimplePath (StepAdj S p) (d.m - 2) (fun k => d.q (1 + k)) where
  step k hk := by
    refine ⟨hv.q_ne (by omega) (by omega) (by omega), d.r (1 + k), d.r (1 + (k + 1)),
      hv.central (1 + k) (by omega), hv.central (1 + (k + 1)) (by omega), ?_, ?_⟩
    · have h := (htr (1 + k) (by omega)).2
      rwa [show 1 + k + 1 = 1 + (k + 1) by omega] at h
    · have h := (htr (1 + k) (by omega)).1
      rwa [show 1 + k + 1 = 1 + (k + 1) by omega] at h
  inj j k hj hk hne := hv.q_ne (by omega) (by omega) (by omega)

/-- Per-pivot bound on `GoodMiss` using the `μ = 2` minimal path subcover. -/
private theorem goodMiss_row {c : ArrangementRuns S} (hc : Input S c) (ht : 0 < t)
    (hp : p ∈ S) :
    ((S.filter (GoodMiss S t Δ p)).card : ℤ) ≤
      (t : ℤ) * (c.system.pivot p).charge + 9 * ((badSet S Δ).card : ℤ) := by
  let A := S.filter (GoodMiss S t Δ p)
  let Llong := (c.runs p).filter fun d => t + 3 ≤ d.m
  let Rlong : Finset Run := Llong.toFinset ∪ (Llong.map Run.flip).toFinset
  have hR (d : Run) (hd : d ∈ Rlong) : d.Valid S p ∧ d.Traced S p ∧ t + 3 ≤ d.m := by
    simp only [Rlong, mem_union, List.mem_toFinset, List.mem_map, Llong, List.mem_filter,
      decide_eq_true_eq] at hd
    rcases hd with ⟨hrun, hlen⟩ | ⟨d₀, ⟨hrun, hlen⟩, rfl⟩
    · exact ⟨c.valid p hp d hrun, (hc.witnessed p hp d hrun).2, hlen⟩
    · exact ⟨(c.valid p hp d₀ hrun).flip, ((hc.witnessed p hp d₀ hrun).2).flip, hlen⟩
  let Ulong := Rlong.biUnion runInterior
  -- Part 1: points of `S.erase p \ Ulong` pay via `c.system.charge_subset`.
  let K := S.erase p \ Ulong
  have hKsub : K ⊆ S.erase p := sdiff_subset
  have hpart1 : (K.card : ℤ) ≤ (t : ℤ) * (c.system.pivot p).charge := by
    have htot := OrchardLosses.total_le (c.system.strips p)
      (f := fun T => ((K ∩ T).card : ℤ)) (g := fun _ => (2 * (t + 2) : ℤ)) (by
        intro T hT
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
        have hv := c.valid p hp d hd
        by_cases hlen : t + 3 ≤ d.m
        · have hdR : d ∈ Rlong := by
            simp only [Rlong, mem_union, List.mem_toFinset, Llong, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inl ⟨hd, hlen⟩
          have hdfR : d.flip ∈ Rlong := by
            simp only [Rlong, mem_union, List.mem_toFinset, List.mem_map, Llong, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inr ⟨d, ⟨hd, hlen⟩, rfl⟩
          let ends : Finset Point := {d.q 0, d.r 0, d.q (d.m - 1), d.r (d.m - 1)}
          have hsub : K ∩ d.partners ⊆ ends := by
            intro y hy
            obtain ⟨hyK, hyp⟩ := mem_inter.mp hy
            have hnotU : y ∉ Ulong := (mem_sdiff.mp hyK).2
            rcases Run.partners_cases hyp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · by_cases he : i = 0 ∨ i = d.m - 1
              · rcases he with rfl | rfl <;> simp [ends]
              · exact (hnotU (mem_biUnion.mpr ⟨d, hdR,
                  mem_image_of_mem d.q (mem_Ico.mpr ⟨by omega, by omega⟩)⟩)).elim
            · by_cases he : i = 0 ∨ i = d.m - 1
              · rcases he with rfl | rfl <;> simp [ends]
              · exact (hnotU (mem_biUnion.mpr ⟨d.flip, hdfR,
                  mem_image_of_mem d.flip.q (mem_Ico.mpr ⟨by omega, by change i < d.m - 1; omega⟩)⟩)).elim
          have hends : ends.card ≤ 4 := by
            unfold ends
            apply (card_insert_le _ _).trans
            apply Nat.succ_le_succ
            apply (card_insert_le _ _).trans
            apply Nat.succ_le_succ
            exact (card_insert_le _ _).trans (by simp)
          have hle := (card_le_card hsub).trans hends
          omega
        · have hle := (card_le_card (inter_subset_right (s₁ := K) (s₂ := d.partners))).trans_eq hv.card
          omega)
    rw [OrchardLosses.total_const] at htot
    have hchg := c.system.charge_subset hKsub
    rw [OrchardTail.Pivot.charge, System.count]
    have hholes := (c.system.pivot p).holes_nn
    have h1 : (1 : ℤ) ≤ t := by omega
    have h2 : (2 * (t + 2) : ℤ) ≤ 8 * t := by omega
    nlinarith only [htot, hchg, hholes, h1, h2,
      Int.natCast_nonneg (c.system.strips p).length]
  -- Part 2: `A ∩ Ulong ∩ goodSet S Δ` via minimal path subcover (`μ = 2`) and `badIndices_card_le`.
  have hpart2 : (A ∩ Ulong ∩ goodSet S Δ).card ≤ 8 * (badSet S Δ).card := by
    obtain ⟨R', hR'sub, hR'cov, hR'mult⟩ :=
      minimal_path_subcover (Adj := StepAdj S p) (fun _ _ => stepAdj_symm)
        (fun _ _ _ _ => stepAdj_deg2 hc.spans) Rlong
        (fun d => d.m - 2) (fun d k => d.q (1 + k))
        (fun d hd => run_simplePath (hR d hd).1 (hR d hd).2.1)
    have hR'cov' : R'.biUnion runInterior = Ulong := by
      ext y
      have hmem := Finset.ext_iff.mp hR'cov y
      simpa only [Ulong, mem_biUnion, runInterior_eq_range, mem_image] using hmem
    have hsubU : A ∩ Ulong ∩ goodSet S Δ ⊆ R'.biUnion fun d => (A ∩ goodSet S Δ) ∩ runInterior d := by
      intro y hy
      obtain ⟨hyAU, hyG⟩ := mem_inter.mp hy
      obtain ⟨hyA, hyU⟩ := mem_inter.mp hyAU
      rw [← hR'cov'] at hyU
      obtain ⟨d, hdR', hyd⟩ := mem_biUnion.mp hyU
      exact mem_biUnion.mpr ⟨d, hdR', mem_inter.mpr ⟨mem_inter.mpr ⟨hyA, hyG⟩, hyd⟩⟩
    have hper (d : Run) (hd : d ∈ R') :
        ((A ∩ goodSet S Δ) ∩ runInterior d).card ≤ 4 * (runInterior d ∩ badSet S Δ).card := by
      obtain ⟨hdv, hdtr, hdlen⟩ := hR d (hR'sub hd)
      let bad : ℕ → Prop := fun j => Δ < defectDegree S (d.q j)
      have hsubB : (A ∩ goodSet S Δ) ∩ runInterior d ⊆ (Grid.badIndices d.m t bad).image d.q := by
        intro y hy
        obtain ⟨hyAG, hyd⟩ := mem_inter.mp hy
        obtain ⟨hyA, hyG⟩ := mem_inter.mp hyAG
        obtain ⟨i, hiIco, rfl⟩ := mem_image.mp hyd
        refine mem_image_of_mem d.q (mem_filter.mpr ⟨hiIco, ?_⟩)
        rintro ⟨a, haB, hai, hia, hgb⟩
        have hbounds := Grid.blockStarts_bounds ht (by omega : t + 2 ≤ d.m) haB
        have hgw : Pencil.GoodWindow S t Δ d i := by
          refine ⟨a, hbounds.1, hbounds.2, hai, hia, hgb.trans (Nat.mul_le_mul_left 2 ?_)⟩
          apply card_le_card
          intro k hk
          simp only [mem_filter, bad, not_lt] at hk ⊢
          exact hk
        have hlow : defectDegree S (d.q i) ≤ Δ := (mem_filter.mp hyG).2
        have hseen : GoodSeen S t Δ p (d.q i) :=
          ⟨d.r i, ⟨⟨d, i, hdv, hdtr, hdlen, (mem_Ico.mp hiIco).1,
            by have := (mem_Ico.mp hiIco).2; omega, rfl, rfl, hlow, hgw⟩⟩⟩
        exact (mem_filter.mp hyA).2.2 hseen
      have hbadbound : (Grid.badIndices d.m t bad).card ≤ 4 * (runInterior d ∩ badSet S Δ).card := by
        refine (Grid.badIndices_card_le d.m t bad ht (by omega)).trans (Nat.mul_le_mul_left 4 ?_)
        apply card_le_card_of_injOn d.q
        · intro j hj
          simp only [mem_coe, mem_filter] at hj
          obtain ⟨hjIco, hjbad⟩ := hj
          have hjm : j < d.m := by have := (mem_Ico.mp hjIco).2; omega
          exact mem_inter.mpr ⟨mem_image_of_mem d.q hjIco,
            mem_filter.mpr ⟨(hdv.central j hjm).q_mem, hjbad⟩⟩
        · intro j₁ hj₁ j₂ hj₂ eq
          simp only [mem_coe, mem_filter, mem_Ico] at hj₁ hj₂
          exact by_contra fun hne => hdv.q_ne (by omega) (by omega) hne eq
      calc
        ((A ∩ goodSet S Δ) ∩ runInterior d).card
            ≤ ((Grid.badIndices d.m t bad).image d.q).card := card_le_card hsubB
        _ ≤ (Grid.badIndices d.m t bad).card := card_image_le
        _ ≤ 4 * (runInterior d ∩ badSet S Δ).card := hbadbound
    have hagg : ∑ d ∈ R', (runInterior d ∩ badSet S Δ).card ≤ 2 * (badSet S Δ).card := by
      have hfam := Grid.family_inter_sum_le R' runInterior (badSet S Δ) 2 fun z _ => by
        refine (card_le_card ?_).trans (hR'mult z)
        intro d hd
        simp only [mem_filter] at hd ⊢
        obtain ⟨hdR', hzd⟩ := hd
        refine ⟨hdR', ?_⟩
        rw [runInterior_eq_range] at hzd
        obtain ⟨k, hk, hkq⟩ := mem_image.mp hzd
        simp only [mem_image]
        exact ⟨k, hk, hkq⟩
      refine le_trans (sum_le_sum fun d _ => card_le_card ?_) hfam
      intro x hx
      simp only [mem_inter] at hx ⊢
      exact hx
    calc
      (A ∩ Ulong ∩ goodSet S Δ).card
          ≤ (R'.biUnion fun d => (A ∩ goodSet S Δ) ∩ runInterior d).card := card_le_card hsubU
      _ ≤ ∑ d ∈ R', ((A ∩ goodSet S Δ) ∩ runInterior d).card := card_biUnion_le
      _ ≤ ∑ d ∈ R', 4 * (runInterior d ∩ badSet S Δ).card := sum_le_sum hper
      _ = 4 * ∑ d ∈ R', (runInterior d ∩ badSet S Δ).card := by rw [mul_sum]
      _ ≤ 4 * (2 * (badSet S Δ).card) := Nat.mul_le_mul_left 4 hagg
      _ = 8 * (badSet S Δ).card := by ring
  -- Combine Parts 1, 2, and `badSet S Δ`.
  have hsplit : A ⊆ K ∪ ((A ∩ Ulong ∩ goodSet S Δ) ∪ badSet S Δ) := by
    intro y hy
    obtain ⟨hyS, hne, _⟩ := mem_filter.mp hy
    by_cases hyU : y ∈ Ulong
    · by_cases hyB : Δ < defectDegree S y
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hyS, hyB⟩))
      · exact mem_union_right _ (mem_union_left _
          (mem_inter.mpr ⟨mem_inter.mpr ⟨hy, hyU⟩, mem_filter.mpr ⟨hyS, Nat.le_of_not_lt hyB⟩⟩))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne.symm, hyS⟩, hyU⟩)
  have hcardA : A.card ≤ K.card + (A ∩ Ulong ∩ goodSet S Δ).card + (badSet S Δ).card := by
    have h1 := (card_le_card hsplit).trans (card_union_le _ _)
    have h2 := card_union_le (A ∩ Ulong ∩ goodSet S Δ) (badSet S Δ)
    omega
  have hpart2' : ((A ∩ Ulong ∩ goodSet S Δ).card : ℤ) ≤ 8 * ((badSet S Δ).card : ℤ) := by
    exact_mod_cast hpart2
  have hcardA' : (A.card : ℤ) ≤ (K.card : ℤ) + ((A ∩ Ulong ∩ goodSet S Δ).card : ℤ) +
      ((badSet S Δ).card : ℤ) := by
    exact_mod_cast hcardA
  linarith only [hcardA', hpart1, hpart2']

/-- Intermediate bound on `GoodMiss` before multiplying by `Δ + 1`. -/
theorem goodMiss_card_bound {c : ArrangementRuns S} (hc : Input S c) (ht : 0 < t) :
    Grid.mass S S (GoodMiss S t Δ) ≤
      90 * t * defects S + 9 * S.card * (badSet S Δ).card := by
  have hs : (∑ p ∈ S, ((S.filter (GoodMiss S t Δ p)).card : ℤ)) ≤
      ∑ p ∈ S, ((t : ℤ) * (c.system.pivot p).charge + 9 * ((badSet S Δ).card : ℤ)) :=
    sum_le_sum fun p hp => goodMiss_row hc ht hp
  rw [sum_add_distrib, ← mul_sum, ← System.total_charge, sum_const, nsmul_eq_mul] at hs
  have hchg := mul_le_mul_of_nonneg_left hc.charge (Int.natCast_nonneg t)
  have htot : ((Grid.mass S S (GoodMiss S t Δ) : ℕ) : ℤ) ≤
      ((90 * t * defects S + 9 * S.card * (badSet S Δ).card : ℕ) : ℤ) := by
    rw [Grid.rowCount, Nat.cast_sum]
    push_cast
    linarith only [hs, hchg]
  exact_mod_cast htot

/-- Global ordered-pair loss bound for `GoodMiss S t Δ` (division-free in `ℕ`). -/
theorem goodMiss_bound {c : ArrangementRuns S} (hc : Input S c) (ht : 0 < t) :
    (Δ + 1) * Grid.mass S S (GoodMiss S t Δ) ≤
      90 * t * (Δ + 1) * defects S + 18 * S.card * defects S := by
  have hm := Nat.mul_le_mul_left (Δ + 1) (goodMiss_card_bound (Δ := Δ) hc ht)
  have hb := badSet_card_bound S Δ
  calc
    (Δ + 1) * Grid.mass S S (GoodMiss S t Δ)
        ≤ (Δ + 1) * (90 * t * defects S + 9 * S.card * (badSet S Δ).card) := hm
    _ = 90 * t * (Δ + 1) * defects S + 9 * S.card * ((Δ + 1) * (badSet S Δ).card) := by ring
    _ ≤ 90 * t * (Δ + 1) * defects S + 9 * S.card * (2 * defects S) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (9 * S.card) hb) _
    _ = 90 * t * (Δ + 1) * defects S + 18 * S.card * defects S := by ring

private def goodVia (S : Finset Point) (t Δ B : ℕ) (x y : Point) : Prop :=
  ∃ z, Regular S x y z ∧ GoodUnsafe S t Δ B x z

private theorem goodVia_le (S : Finset Point) (t Δ B : ℕ) :
    Grid.mass S S (goodVia S t Δ B) ≤ Grid.mass S S (GoodUnsafe S t Δ B) := by
  rw [Grid.rowCount, Grid.rowCount]
  apply sum_le_sum
  intro x _
  apply mate_bound (S := S) x
  intro y h
  obtain ⟨_, z, r, e⟩ := mem_filter.mp h
  exact ⟨z, mem_filter.mpr ⟨r.r_mem, e⟩, r⟩

theorem goodClean_bad_loss (S : Finset Point) (t Δ B : ℕ) :
    uncovered S (GoodClean S t Δ B) ≤ 6 * Grid.mass S S (GoodBad S t Δ B) := by
  let E := fun x y => GoodUnsafe S t Δ B x y ∨ goodVia S t Δ B x y ∨ goodVia S t Δ B y x
  have hu : uncovered S (GoodClean S t Δ B) ≤ Grid.mass S S E := by
    rw [Grid.rowCount]
    apply sum_le_sum
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨hy, hn, h⟩ := mem_filter.mp hy
    simp only [mem_filter]
    refine ⟨hy, ?_⟩
    by_contra he
    have a : ¬ GoodUnsafe S t Δ B x y := fun e => he (.inl e)
    have hs : GoodSeen S t Δ x y := by
      by_contra e
      exact a (.inl ⟨hn, .inl e⟩)
    obtain ⟨z, ⟨w⟩⟩ := hs
    exact h ⟨z, w.reg.r_mem, w.reg, a, fun e => he (.inr (.inl ⟨z, w.reg, e⟩)),
      fun e => he (.inr (.inr ⟨z, w.reg.swap, e⟩))⟩
  have ha : Grid.mass S S (GoodUnsafe S t Δ B) ≤ 2 * Grid.mass S S (GoodBad S t Δ B) := by
    rw [two_mul]
    conv => rhs; rhs; rw [Grid.transpose]
    exact mass_or _ _ _
  have hb := mass_or S (goodVia S t Δ B) (fun x y => goodVia S t Δ B y x)
  rw [← Grid.transpose S S (goodVia S t Δ B)] at hb
  have hc : Grid.mass S S E ≤ Grid.mass S S (GoodUnsafe S t Δ B) +
      Grid.mass S S (fun x y => goodVia S t Δ B x y ∨ goodVia S t Δ B y x) := mass_or _ _ _
  have := goodVia_le S t Δ B
  omega

theorem goodClean_split_loss (S : Finset Point) (t Δ B : ℕ) :
    uncovered S (GoodClean S t Δ B) ≤
      6 * (Grid.mass S S (GoodMiss S t Δ) + Grid.mass S S (RichPairAt S (t + 3) B)) := by
  apply (goodClean_bad_loss S t Δ B).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (mass_or S (GoodMiss S t Δ) (RichPairAt S (t + 3) B))
  rw [Grid.rowCount, Grid.rowCount]
  refine sum_le_sum fun x _ => card_le_card ?_
  intro y hy
  simp only [mem_filter] at hy ⊢
  obtain ⟨hy, hne, h⟩ := hy
  exact ⟨hy, h.imp_left (fun a => ⟨hne, a⟩)⟩

/-- Global division-free ordered-pair loss bound for `GoodClean S t Δ B`. -/
theorem goodClean_loss {c : ArrangementRuns S} (hc : Input S c) (ht : 0 < t) :
    (Δ + 1) * uncovered S (GoodClean S t Δ B) ≤
      540 * t * (Δ + 1) * defects S + 108 * S.card * defects S +
        6 * (Δ + 1) * Grid.mass S S (RichPairAt S (t + 3) B) := by
  have hsp := Nat.mul_le_mul_left (Δ + 1) (goodClean_split_loss S t Δ B)
  have hms := goodMiss_bound (Δ := Δ) hc ht
  calc
    (Δ + 1) * uncovered S (GoodClean S t Δ B)
        ≤ (Δ + 1) * (6 * (Grid.mass S S (GoodMiss S t Δ) +
            Grid.mass S S (RichPairAt S (t + 3) B))) := hsp
    _ = 6 * ((Δ + 1) * Grid.mass S S (GoodMiss S t Δ)) +
          6 * (Δ + 1) * Grid.mass S S (RichPairAt S (t + 3) B) := by ring
    _ ≤ 6 * (90 * t * (Δ + 1) * defects S + 18 * S.card * defects S) +
          6 * (Δ + 1) * Grid.mass S S (RichPairAt S (t + 3) B) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 6 hms) _
    _ = 540 * t * (Δ + 1) * defects S + 108 * S.card * defects S +
          6 * (Δ + 1) * Grid.mass S S (RichPairAt S (t + 3) B) := by ring

end Filtering

/-! ### Part 4: Concurrent Bridge to `SymLive` and `goodActive` -/

section ConcurrentBridge

variable {S : Finset Point} {t Δ : ℕ} {x y z : Point} {A B C : Set Point}
variable {O : Homogeneous} {g : Rechart}

/-- Any concurrent `GoodCoordinated` triple produces `SymLive` and places all
three vertices into `goodActive S t Δ g`, ready for `dominant_pencil_contradiction`. -/
theorem goodCoordinated_concurrent_live
    (h : GoodCoordinated S t Δ x y z)
    (ho : ProjectiveCubic.Normal O) (hg : Pencil.Pole S O g)
    (hfr : Sync.Frame S x y z A B C)
    (ha : Pencil.On O A) (hb : Pencil.On O B) (hc : Pencil.On O C) :
    Pencil.SymLive S t g x y z ∧
      x ∈ Pencil.goodActive S t Δ g ∧
      y ∈ Pencil.goodActive S t Δ g ∧
      z ∈ Pencil.goodActive S t Δ g := by
  obtain ⟨hxdeg, hydeg, hzdeg, w, v, k, lw, lv, lk, gw, gv, gk,
    a, b, c, fr, aw, av, ak, uniq⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := uniq A B C hfr
  have fb : Sync.Frame S y z x B C A :=
    ⟨fr.2.1, fr.2.2.1, fr.1, fr.2.2.2.2.1, fr.2.2.2.2.2, fr.2.2.2.1⟩
  have fc : Sync.Frame S z x y C A B :=
    ⟨fr.2.2.1, fr.1, fr.2.1, fr.2.2.2.2.2, fr.2.2.2.1, fr.2.2.2.2.1⟩
  have hgl_x := Pencil.GoodLive.of_sync fr aw lw ho hg ha hb hc hydeg gw
  have hgl_y := Pencil.GoodLive.of_sync fb av lv ho hg hb hc ha hzdeg gv
  have hgl_z := Pencil.GoodLive.of_sync fc ak lk ho hg hc ha hb hxdeg gk
  exact ⟨⟨hgl_x.live, hgl_y.live, hgl_z.live⟩, hgl_z.mem, hgl_x.mem, hgl_y.mem⟩

/-- Existential-frame wrapper around `goodCoordinated_concurrent_live`. -/
theorem goodCoordinated_of_concurrent
    (h : GoodCoordinated S t Δ x y z)
    (ho : ProjectiveCubic.Normal O) (hg : Pencil.Pole S O g)
    (hconc : ∃ A B C, Sync.Frame S x y z A B C ∧
      Pencil.On O A ∧ Pencil.On O B ∧ Pencil.On O C) :
    Pencil.SymLive S t g x y z ∧
      x ∈ Pencil.goodActive S t Δ g ∧
      y ∈ Pencil.goodActive S t Δ g ∧
      z ∈ Pencil.goodActive S t Δ g := by
  obtain ⟨A, B, C, hfr, ha, hb, hc⟩ := hconc
  exact goodCoordinated_concurrent_live h ho hg hfr ha hb hc

end ConcurrentBridge

#print axioms three_paths_cover
#print axioms minimal_path_subcover
#print axioms goodClean_linear
#print axioms goodCoordinate
#print axioms goodMiss_card_bound
#print axioms goodMiss_bound
#print axioms goodClean_loss
#print axioms goodCoordinated_concurrent_live
#print axioms goodCoordinated_of_concurrent

end Orchard.RealRows.TheoremC
