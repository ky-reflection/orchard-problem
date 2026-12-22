import research.translation.DefectGap

/-!
Exact loss on deleting one label. No geometry, finiteness of the ambient
group, or bound on the population is required for this identity.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A B : Finset G} {κ h : G}

def fibre (κ : G) (B : Finset G) (h : G) :=
  B.filter fun x => κ - (x+x) = h

def eps (κ h : G) : ℕ := if κ - (h+h) = h then 1 else 0

theorem erase_count (hc : CompletionClosed κ B) (hs : A ⊆ B) (hh : B \ A = {h}) :
    (completionPairs κ A).card + 4*A.card + 6*eps κ h =
      A.card*A.card + 1 + 2*(flexes κ B).card + 3*(fibre κ B h).card := by
  have hm : h ∈ B \ A := by rw [hh]; exact mem_singleton_self _
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hm
  have hu : insert h A = B := by rw [← singleton_union,← hh,sdiff_union_of_subset hs]
  have hf : (flexes κ B).card = (flexes κ A).card + eps κ h := by
    rw [← hu,flexes,filter_insert]
    have hn : h ∉ flexes κ A := fun he => ha (mem_flexes.mp he).1
    have he : (3:ℕ) • h = κ ↔ κ - (h+h) = h := by
      rw [sub_eq_iff_eq_add,three_nsmul,eq_comm]
    simp only [he]
    unfold eps
    split
    · exact card_insert_of_notMem hn
    rfl
  have ht : A \ tangentPoints κ A = fibre κ A h := by
    ext x
    simp only [mem_sdiff,tangentPoints,fibre,mem_filter]
    by_cases hx : x ∈ A
    · have hx' := hc x (hs hx) x (hs hx)
      have he : κ - (x+x) ∉ A ↔ κ - (x+x) = h := by
        rw [← mem_singleton,← hh,mem_sdiff,and_iff_right hx']
      simp [hx,he]
    simp [hx]
  have hv : (fibre κ B h).card = (fibre κ A h).card + eps κ h := by
    have hn : h ∉ fibre κ A h := fun he => ha (mem_filter.mp he).1
    rw [← hu,fibre,filter_insert]
    unfold eps
    split
    · exact card_insert_of_notMem hn
    rfl
  have hq : (missingPairs κ {h}).card + eps κ h = 1 := by
    by_cases he : κ - (h+h) = h <;> simp [missingPairs,eps,he]
    rw [filter_true_of_mem (by intro x hx; rw [mem_singleton] at hx; subst x; exact he),card_singleton]
  have h₁ := hc.complementary hs
  rw [hh,card_singleton,mul_one] at h₁
  have h₂ := card_sdiff_add_card_eq_card (show tangentPoints κ A ⊆ A from filter_subset _ _)
  rw [ht] at h₂
  have := card_missingPairs_identity κ A
  omega

theorem fibre_bound (hc : CompletionClosed κ B)
    (h₂ : ∀ t : G, (B.filter fun y => (2 : ℕ) • y = t).card ≤ 4) (h : G) :
    (fibre κ B h).card ≤ Nat.gcd 4 B.card := by
  let f := fun x : G => κ - (x+x)
  let F := fibre κ B h
  by_cases hn : F.Nonempty
  case neg => rw [show fibre κ B h = ∅ from not_nonempty_iff_eq_empty.mp hn,card_empty]; omega
  obtain ⟨p,hp⟩ := hn
  have trans {x y z : G} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
      x-y+z ∈ B := by
    rw [show x-y+z = κ - (y+(κ-(x+z))) by abel]
    exact hc _ hy _ (hc _ hx _ hz)
  have hcard (u : G) (hu : u ∈ B.image f) : (B.filter fun z => f z = u).card = F.card := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨hp',hph⟩ := mem_filter.mp hp
    apply card_bij (fun z _ => z-y+p)
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨trans hz hy hp',?_⟩
      unfold f at he
      linear_combination (norm := abel) he + hph
    · intro i _ j _ he
      exact sub_left_inj.mp (add_right_cancel he)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    refine ⟨z-p+y,mem_filter.mpr ⟨trans hz hp' hy,?_⟩,by abel⟩
    unfold f
    linear_combination (norm := abel) he - hph
  have hd : F.card ∣ B.card := by
    have he := card_eq_sum_card_fiberwise (f := f)
      (show Set.MapsTo f ↑B ↑(B.image f) from fun x hx => mem_image_of_mem _ hx)
    rw [sum_congr rfl hcard,sum_const,smul_eq_mul] at he
    exact dvd_of_mul_left_eq _ he.symm
  have hle : F.card ≤ 4 := by
    apply le_trans _ (h₂ (κ-h))
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by rw [two_nsmul,← he,sub_sub_cancel]⟩
  have hne : F.card ≠ 3 := by
    intro h3
    obtain ⟨x,y,z,hxy,hxz,hyz,hF⟩ := card_eq_three.mp h3
    have hx : x ∈ F := by simp [hF]
    have hy : y ∈ F := by simp [hF]
    have hz : z ∈ F := by simp [hF]
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    have hw : x-y+z ∈ F := mem_filter.mpr ⟨trans hx hy hz,by
      linear_combination (norm := abel) ex - ey + ez⟩
    simp only [hF,mem_insert,mem_singleton] at hw
    rcases hw with hw|hw|hw
    · exact hyz (by linear_combination (norm := abel) -hw)
    · exact hxz (by linear_combination (norm := abel) -ex + ey - hw)
    exact hxy (by linear_combination (norm := abel) hw)
  have hpos := card_pos.mpr (show F.Nonempty from ⟨p,hp⟩)
  have h4 : F.card ∣ 4 := by
    rcases (show F.card = 1 ∨ F.card = 2 ∨ F.card = 4 by omega) with h|h|h <;> rw [h] <;> decide
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by decide)) (Nat.dvd_gcd h4 hd)

#print axioms erase_count
#print axioms fibre_bound
end Orchard.RealRows.Second
