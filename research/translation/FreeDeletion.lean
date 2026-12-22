import research.translation.ManyCount
import research.translation.SecondExamples

/-! Choosing an optimal deletion set by avoiding sums of three labels,
including repetitions. No search over finite groups is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second

variable {K : Type} [AddCommGroup K] [DecidableEq K] [Fintype K]

def occupied (j : ℕ) := j.choose 2 + 6*j + 3

def partners (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] :=
  (univ : Finset K).image fun x => -(x+x)

theorem partners_count (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] :
    Fintype.card K = (partners K).card * (fibre 0 (univ : Finset K) 0).card := by
  have he := card_eq_sum_card_image (fun x : K => 0 - (x+x)) univ
  rw [card_univ] at he
  have hf : (univ : Finset K).image (fun x => 0 - (x+x)) = partners K := by
    simp only [partners,zero_sub]
  rw [hf] at he
  have hh (h : K) (hh : h ∈ partners K) :
      (fibre 0 univ h).card = (fibre 0 (univ : Finset K) 0).card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hh
    exact shifted_two z
  exact he.trans ((sum_congr rfl hh).trans (by rw [sum_const,smul_eq_mul]))

def free (R : Finset K) := ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, -(x+y) ≠ z

theorem extend_free {R : Finset K} (hr : free R)
    (h₃ : (flexes 0 (univ : Finset K)).card ≤ 3)
    (h₂ : (fibre 0 (univ : Finset K) 0).card ≤ 4)
    (hsize : occupied R.card < (partners K).card) :
    ∃ a ∈ partners K, a ∉ R ∧ free (insert a R) := by
  let cut := (R.powersetCard 2).image (fun s => -(∑ x ∈ s, x))
  let dbl := R.image (fun x => -(x+x))
  let pre := R.biUnion (fibre 0 univ)
  let bad := cut ∪ dbl ∪ pre ∪ R ∪ flexes 0 univ
  have hc : cut.card ≤ R.card.choose 2 := card_image_le.trans (card_powersetCard _ _).le
  have hd : dbl.card ≤ R.card := card_image_le
  have hp : pre.card ≤ R.card * 4 := by
    apply card_biUnion_le.trans
    have hu (h : K) (_ : h ∈ R) : (fibre 0 univ h).card ≤ 4 := by
      rcases (fibre 0 univ h).eq_empty_or_nonempty with he|⟨z,hz⟩
      · simp [he]
      have hz' := (mem_filter.mp hz).2
      rw [zero_sub] at hz'
      rw [← hz',shifted_two]
      exact h₂
    simpa using sum_le_sum hu
  have hb : bad.card ≤ occupied R.card := by
    unfold occupied bad
    have := card_union_le cut dbl
    have := card_union_le (cut ∪ dbl) pre
    have := card_union_le (cut ∪ dbl ∪ pre) R
    have := card_union_le (cut ∪ dbl ∪ pre ∪ R) (flexes 0 univ)
    omega
  obtain ⟨a,ha,hna⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt hsize)
  simp only [bad,mem_union,not_or] at hna
  obtain ⟨⟨⟨⟨hcut,hdbl⟩,hpre⟩,har⟩,hflex⟩ := hna
  have h0 : -(a+a) ≠ a := fun he => hflex (mem_flexes.mpr ⟨mem_univ _,by rw [zero_sub,he]⟩)
  have h1 (x : K) (hx : x ∈ R) : -(a+a) ≠ x := fun he =>
    hpre (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,by rw [zero_sub,he]⟩⟩)
  have h2 (x : K) (hx : x ∈ R) (y : K) (hy : y ∈ R) : -(x+y) ≠ a := by
    intro he
    by_cases h : x = y
    · subst y
      exact hdbl (mem_image.mpr ⟨x,hx,he⟩)
    apply hcut
    refine mem_image.mpr ⟨{x,y},mem_powersetCard.mpr ⟨?_,by simp [h]⟩,by simpa [h] using he⟩
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption
  refine ⟨a,ha,har,?_⟩
  intro x hx y hy z hz he
  simp only [mem_insert] at hx hy hz
  rcases hx with rfl|hx <;> rcases hy with rfl|hy <;> rcases hz with rfl|hz
  · exact h0 he
  · exact h1 z hz he
  · exact h1 y hy (by linear_combination (norm := abel) he)
  · exact h2 y hy z hz (by linear_combination (norm := abel) he)
  · exact h1 x hx (by linear_combination (norm := abel) he)
  · exact h2 x hx z hz (by linear_combination (norm := abel) he)
  · exact h2 x hx y hy he
  exact hr x hx y hy z hz he

theorem choose_free (r : ℕ)
    (h₃ : (flexes 0 (univ : Finset K)).card ≤ 3)
    (h₂ : (fibre 0 (univ : Finset K) 0).card ≤ 4)
    (hsize : occupied (r-1) < (partners K).card) :
    ∃ R ⊆ partners K, R.card = r ∧ free R := by
  induction r with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [free]⟩
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hsize
    have hle : occupied (r-1) ≤ occupied r := by
      unfold occupied
      have := Nat.choose_le_choose 2 (Nat.sub_le r 1)
      omega
    obtain ⟨R,hs,hc,hr⟩ := ih (hle.trans_lt hsize)
    obtain ⟨a,ha,hna,hf⟩ := extend_free hr h₃ h₂ (hc.symm ▸ hsize)
    exact ⟨insert a R,insert_subset ha hs,by rw [card_insert_of_notMem hna,hc],hf⟩

theorem free_count {R : Finset K} (hs : R ⊆ partners K) (hr : free R) :
    (completionPairs 0 (univ \ R)).card + (R.card+3)*(univ \ R).card =
      (univ \ R).card*(univ \ R).card + R.card*R.card +
      2*(flexes 0 (univ : Finset K)).card + 3*(R.card*(fibre 0 (univ : Finset K) 0).card) := by
  have h₁ : tangentPoints 0 R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    rw [zero_sub] at h'
    exact hr x h x h _ h' rfl
  have h₂ : completionPairs 0 R = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hx
    obtain ⟨h,h',hz,_⟩ := mem_completionPairs.mp hx
    rw [zero_sub] at hz
    exact hr x h y h' _ hz rfl
  have h₃ := card_completionPairs_eq_six 0 R
  rw [h₂,card_empty] at h₃
  have hf (h : K) (hh : h ∈ R) : (fibre 0 univ h).card = (fibre 0 (univ : Finset K) 0).card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp (hs hh)
    exact shifted_two z
  have ht := erase_many (completionClosed_univ 0) (subset_univ (univ \ R))
    (show univ \ (univ \ R) = R by ext; simp)
  rw [h₁,card_empty,sum_congr rfl hf,sum_const,smul_eq_mul] at ht
  omega

#print axioms choose_free
#print axioms free_count

end Orchard.RealRows.Second
