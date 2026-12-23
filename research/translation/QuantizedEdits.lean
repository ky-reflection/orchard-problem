import research.translation.SharpRecovery
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
variable {S : Finset Point} {H K : Finset Homogeneous}
namespace Spectrum
variable {A : Finset Point} {t k : ℕ}

/-- The open decoding ball. Outside this regime the default value of
the weight carries no assertion about the existence of a parent. -/
def decodes (S : Finset Point) (H : Finset Homogeneous) :=
  Parent H ∧ 3 * edits S H < S.card

def holes (S : Finset Point) (H : Finset Homogeneous) := (H \ S.image lift).card
def outside (S : Finset Point) (H : Finset Homogeneous) := (S.image lift \ H).card
def cost (S : Finset Point) (H : Finset Homogeneous) := holes S H + 2 * outside S H
def weight (S : Finset Point) :=
  if h : ∃! H, decodes S H then cost S (Classical.choose h) else 0

theorem read_model (hn : 27 ≤ S.card) (h : decodes S H) : weight S = cost S H := by
  have u : ∃! K, decodes S K := ⟨H,h,fun K e => third_radius hn e.1 h.1 e.2 h.2⟩
  rw [weight,dite_eq_left u,(Classical.choose_spec u).2 H h |>.symm]

theorem decode_near (hn : 60000^3 ≤ S.card) (hr : InRange S) (h : NearParent S H) :
    decodes S H ∧ weight S = cost S H ∧ weight S ≤ 2508 * budget S := by
  have k := canonical_size hn hr
  have l := h.2
  have d : decodes S H := ⟨h.1,by omega⟩
  have e := read_model (by omega) d
  refine ⟨d,e,?_⟩
  rw [edits_eq] at l
  rw [e,cost,holes,outside]
  omega

def lost (S A : Finset Point) := (tripleLines A \ tripleLines S).card
def gained (S A : Finset Point) := (tripleLines S \ tripleLines A).card

theorem balance (S A : Finset Point) :
    triples S + lost S A = triples A + gained S A := by
  have u := card_sdiff_add_card_inter (tripleLines S) (tripleLines A)
  have v := card_sdiff_add_card_inter (tripleLines A) (tripleLines S)
  rw [inter_comm] at v
  unfold triples lost gained
  omega

/-- Count actual destroyed lines once. A single exterior point can
witness many losses and a single loss can have many witnesses. -/
theorem lost_le (sub : A ⊆ S) (cap : ∀ p ∈ S \ A, (incidentLines A p 3).card ≤ k) :
    lost S A ≤ (S \ A).card * k := by
  let f := fun p => incidentLines A p 3
  have s : tripleLines A \ tripleLines S ⊆ (S \ A).biUnion f := by
    intro l hl
    obtain ⟨a,b⟩ := mem_sdiff.mp hl
    obtain ⟨line,count⟩ := mem_tripleLines.mp a
    have n : ¬ pointsOn S l ⊆ pointsOn A l := fun h => b (mem_tripleLines.mpr
      ⟨line,by rw [Subset.antisymm h (filter_subset_filter _ sub),count]⟩)
    obtain ⟨p,hp,np⟩ := not_subset.mp n
    obtain ⟨hs,e⟩ := mem_pointsOn.mp hp
    exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hs,fun ha => np (mem_pointsOn.mpr ⟨ha,e⟩)⟩,
      (mem_incidentLines (by decide)).mpr ⟨⟨line,count⟩,e⟩⟩
  exact (card_le_card s).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ cap))

section Group
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}
  {κ : G} {g : Point → G}

def correction (κ : G) (B X : Finset G) :=
  (missingPairs κ (B \ X)).card + 3*(X \ tangentPoints κ X).card + 2*(flexes κ X).card

theorem pure_identity (hm : GroupModel A κ g) (cl : CompletionClosed κ B)
    (sub : A.image g ⊆ B) :
    2 * defects A + correction κ B (A.image g) =
      ((B \ A.image g).card + 2)*A.card := by
  have l := cl.complementary sub
  have t := card_sdiff_add_card_eq_card (show tangentPoints κ (A.image g) ⊆ A.image g from
    filter_subset _ _)
  have h := card_missingPairs_identity κ (A.image g)
  rw [← hm.count,hm.card_labels] at h
  rw [hm.card_labels] at l t
  have := pair_balance A
  rw [correction,add_mul,mul_comm (B \ _).card]
  omega

theorem edit_identity (hm : GroupModel A κ g) (cl : CompletionClosed κ B)
    (sub : A.image g ⊆ B) (he : A.card + t = S.card) :
    let r := (B \ A.image g).card
    (r + 2*t + 2)*S.card + 6*lost S A =
      2*defects S + correction κ B (A.image g) + t*(t+r+3) + 6*gained S A := by
  dsimp only
  have s := pair_balance S
  rw [← he] at s ⊢
  linear_combination pair_balance A - s + 6*balance S A - pure_identity hm cl sub
end Group

theorem retained_identity (S : Finset Point) {C : Curve} (o : Pt C) (B : Finset (Pt C))
    (cl : letI := asGroup o (medial C); CompletionClosed (star o o) B) :
    letI := asGroup o (medial C)
    let H := B.image Pt.rep
    let A := retained S H
    let e := outside S H
    (cost S H + 2)*S.card + 6*lost S A =
      2*defects S + correction (star o o) B (A.image (label o)) +
        e*(e+holes S H+3) + 6*gained S A := by
  let _ := asGroup o (medial C)
  have hm := (group_model o (medial C) S).restrict (retained_smooth S B)
  have sub : (retained S (B.image Pt.rep)).image (label o) ⊆ B := by
    rw [retained_labels]; exact inter_subset_right
  have d := edit_identity hm cl sub ((Nat.add_comm _ _).trans (outside_count S (B.image Pt.rep)))
  dsimp only at d
  have r : (B \ (retained S (B.image Pt.rep)).image (label o)).card =
      holes S (B.image Pt.rep) := by
    rw [retained_labels,sdiff_inter_self_right,hole_count]; rfl
  rw [r] at d
  exact d

end Spectrum

end Orchard.RealRows.TheoremC
