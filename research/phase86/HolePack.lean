import research.phase86.HoleFirst
import Mathlib.Data.Finset.Max
/-! Adaptive disjoint hexagons in a single group (§3, inequality (2)). -/
open Finset
namespace OrchardAudit86.Hole
open scoped Classical

noncomputable def boxAt (a : Pt) (R : ℕ) := (box R).image (fun p => p + a)
def centered (T : Finset Pt) (a : Pt) := T.image (fun q => q - a)

theorem mem_boxAt {a q : Pt} {R : ℕ} :
    q ∈ boxAt a R ↔ q - a ∈ box R := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    simpa using hp
  · intro h
    exact mem_image.mpr ⟨q-a, h, sub_add_cancel _ _⟩

theorem mem_centered {T : Finset Pt} {p a : Pt} :
    p ∈ centered T a ↔ p + a ∈ T := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa using hq
  · intro h
    exact mem_image.mpr ⟨p+a, h, add_sub_cancel_right _ _⟩

theorem centered_dense {T : Finset Pt} {a : Pt} {h : ℕ}
    (ha : boxAt a h ⊆ T) : box h ⊆ centered T a := by
  intro p hp
  exact mem_centered.mpr (ha (mem_image_of_mem _ hp))

theorem mem_self (a : Pt) (R : ℕ) : a ∈ boxAt a R := by
  rw [mem_boxAt, mem_box]
  simp [inBox,inside]

theorem overlap_box {a b : Pt} {r R : ℕ} (hle : r ≤ R)
    (h : ¬ Disjoint (boxAt a R) (boxAt b r)) :
    b ∈ boxAt a (2*R) := by
  obtain ⟨q,ha,hb⟩ := not_disjoint_iff.mp h
  rw [mem_boxAt,mem_box] at ha hb ⊢
  simp only [inBox,inside,Prod.fst_sub,Prod.snd_sub] at *
  omega

theorem enlarged_count (a : Pt) {R : ℕ} (h : 0 < R) :
    (boxAt a (2*R)).card ≤ 25 * R^2 := by
  apply le_trans (card_image_le)
  apply le_trans (box_upper _)
  have he : 2*(2*R)+1 ≤ 5*R := by omega
  exact (Nat.pow_le_pow_left he _).trans_eq (by ring)

theorem greedy_cover (A : Finset Pt) (r : Pt → ℕ) :
    ∃ B ⊆ A, (B : Set Pt).PairwiseDisjoint (fun a => boxAt a (r a)) ∧
      A ⊆ B.biUnion (fun a => boxAt a (2*r a)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|h
    · exact ⟨∅, empty_subset _, by simp, by simp [h]⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image A r h
    let J := A.filter (fun b => Disjoint (boxAt a (r a)) (boxAt b (r b)))
    have hJ : J ⊆ A := filter_subset _ _
    have hn : a ∉ J := by
      intro h'
      exact disjoint_left.mp (mem_filter.mp h').2 (mem_self _ _) (mem_self _ _)
    obtain ⟨B,hB,hs,hc⟩ := ih J ⟨hJ, fun e => hn (e ha)⟩
    refine ⟨insert a B, insert_subset ha (hB.trans hJ), ?_, ?_⟩
    · intro b hb c hc' hne
      rcases mem_insert.mp hb with rfl|hb' <;> rcases mem_insert.mp hc' with rfl|hc''
      · exact (hne rfl).elim
      · exact (mem_filter.mp (hB hc'')).2
      · exact Disjoint.symm (mem_filter.mp (hB hb')).2
      · exact hs hb' hc'' hne
    intro b hb
    by_cases hd : Disjoint (boxAt a (r a)) (boxAt b (r b))
    · obtain ⟨c,hc',hb'⟩ := mem_biUnion.mp (hc (mem_filter.mpr ⟨hb, hd⟩))
      exact mem_biUnion.mpr ⟨c, mem_insert_of_mem hc', hb'⟩
    exact mem_biUnion.mpr ⟨a, mem_insert_self _ _, overlap_box (hmax b hb) hd⟩

theorem cover_count {A B : Finset Pt} {r : Pt → ℕ}
    (hr : ∀ a ∈ B, 0 < r a)
    (hc : A ⊆ B.biUnion (fun a => boxAt a (2*r a))) :
    A.card ≤ 25 * ∑ a ∈ B, (r a)^2 := by
  rw [mul_sum]
  exact (card_le_card hc).trans (card_biUnion_le.trans
    (sum_le_sum fun a ha => enlarged_count a (hr a ha)))

/-- The reflection data use local coordinates. The true source cell
of each successful trial is obtained by adding the center a. -/
def Witness (T : Finset Pt) (a : Pt) (R : ℕ) (S : Finset Pt) : Prop :=
  S ⊆ missing (centered T a) R ∧ R^2 ≤ 2*10^20*S.card ∧
    ∀ p ∈ S, ∃ (r : Rot) (D : Finset ℤ), R ≤ 20000000*D.card ∧
      ∀ d ∈ D, d ≠ 0 ∧ ∀ i : Role, step p r i d ∈ box R ∩ centered T a

theorem adaptive_cover (T A : Finset Pt) (h : ℕ) (hh : 10^23 ≤ h)
    (ha : ∀ a ∈ A, boxAt a h ⊆ T) :
    ∃ (B : Finset Pt) (r : Pt → ℕ) (S : Pt → Finset Pt), B ⊆ A ∧
      (B : Set Pt).PairwiseDisjoint (fun a => boxAt a (r a)) ∧
      A ⊆ B.biUnion (fun a => boxAt a (2*r a)) ∧
      A.card ≤ 25 * ∑ a ∈ B, (r a)^2 ∧
      ∀ a ∈ B, h < r a ∧ Cross (centered T a) (r a) ∧
        (∀ s < r a, ¬Cross (centered T a) s) ∧ Witness T a (r a) (S a) := by
  have hfirst (a : Pt) (hm : a ∈ A) :
      ∃ (R : ℕ) (S : Finset Pt), h < R ∧ Cross (centered T a) R ∧
        (∀ s < R, ¬Cross (centered T a) s) ∧ Witness T a R S := by
    obtain ⟨R,S,hr,hc,hmin,_,hs,_,hs',hg⟩ :=
      first_reflection _ h hh (centered_dense (ha a hm))
    exact ⟨R,S,hr,hc,hmin,hs,hs',hg⟩
  choose! r S hr hc hmin hg using hfirst
  obtain ⟨B,hB,hs,hcov⟩ := greedy_cover A r
  refine ⟨B,r,S,hB,hs,hcov,cover_count (fun a h' => ?_) hcov,?_⟩
  · exact Nat.zero_lt_of_lt (hr a (hB h'))
  exact fun a h' => ⟨hr a (hB h'),hc a (hB h'),hmin a (hB h'),hg a (hB h')⟩

#print axioms mem_boxAt
#print axioms mem_centered
#print axioms centered_dense
#print axioms mem_self
#print axioms overlap_box
#print axioms enlarged_count
#print axioms greedy_cover
#print axioms cover_count
#print axioms adaptive_cover
end OrchardAudit86.Hole
