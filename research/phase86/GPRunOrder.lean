import research.phase86.GPClean
import research.phase86.GPWindowLoss
import research.translation.GBins

/-! Split the actual pencil at the vertical. A linear chart is used for the
    angular comparison only. Vertical partners are billed separately. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

def chart : Rechart := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,by norm_num [Homogeneous.det]⟩

theorem same_chart (z : Point) : chart.good z ∧ chart.slope z = radial z := by
  refine ⟨by simp [Rechart.good,chart,form],?_⟩
  funext q
  simp [Rechart.slope,Rechart.strip,Rechart.rise,Rechart.image,chart,form,radial]

theorem flat {z p : Point} (h : p.1 ≠ z.1) : chart.Flat z p := by
  simp [Rechart.Flat,Rechart.strip,Rechart.image,chart,form,sub_ne_zero,h]
  exact (same_chart p).1

def finiteAt (S : Finset Point) (z : Point) := S.filter (fun p => p.1 ≠ z.1)

def Solid (S T : Finset Point) (f : Point → ℝ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, ∀ x ∈ S, f p ≤ f x → f x ≤ f q → x ∈ T

variable {S T : Finset Point} {z : Point} {d : Run}

theorem between_run_partners (h : FrameGrid.Noncrossing S T (radial z))
    {p q u v : Point} (hp : p ∈ S ∩ T) (hq : q ∈ S ∩ T)
    (hu : u ∈ S) (hn : u ∉ T) (hv : v ∈ S)
    (hside : radial z u ≤ radial z p ∨ radial z q ≤ radial z u)
    (h₁ : radial z p ≤ radial z v) (h₂ : radial z v ≤ radial z q) : v ∈ T := by
  by_contra hnv
  obtain ⟨hp,hp'⟩ := mem_inter.mp hp
  obtain ⟨hq,hq'⟩ := mem_inter.mp hq
  obtain ⟨he,h₃⟩ := h _ hp _ hq _ hu _ hv hp' hq' hn hnv
  have h₄ := (h _ hq _ hp _ hu _ hv hq' hp' hn hnv).2
  have h₅ := h₁.lt_of_ne (h _ hp _ hq _ hv _ hu hp' hq' hnv hn).2
  have h₆ := h₂.lt_of_ne (h _ hq _ hp _ hv _ hu hq' hp' hnv hn).2.symm
  unfold Rechart.sep at he
  rcases hside with hs|hs
  · have a := hs.lt_of_ne h₃.symm
    have b := a.trans (h₅.trans h₆)
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr a) (sub_pos.mpr h₅))
      (mul_pos_of_neg_of_neg (sub_neg.mpr b) (sub_neg.mpr h₆))).not_ge he
  · have b := hs.lt_of_ne h₄
    have a := (h₅.trans h₆).trans b
    exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr a) (sub_pos.mpr h₅))
      (mul_neg_of_pos_of_neg (sub_pos.mpr b) (sub_neg.mpr h₆))).not_ge he

theorem split_at_cut (h : FrameGrid.Noncrossing S T (radial z)) :
    ∃ U V, S ∩ T = U ∪ V ∧ Solid S U (radial z) ∧ Solid S V (radial z) := by
  by_cases ex : ∃ u ∈ S, u ∉ T
  · obtain ⟨u,hu,hn⟩ := ex
    let A := S ∩ T
    refine ⟨A.filter (fun p => radial z p ≤ radial z u),
      A.filter (fun p => radial z u ≤ radial z p),?_,?_,?_⟩
    · ext p
      simp only [mem_union,mem_filter,A]
      rcases le_total (radial z p) (radial z u) with he|he <;> tauto
    · intro p hp q hq x hx h₁ h₂
      obtain ⟨hp',_⟩ := mem_filter.mp hp
      obtain ⟨hq',hs⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hx,between_run_partners h hp' hq' hu hn hx (.inr hs) h₁ h₂⟩,
        h₂.trans hs⟩
    · intro p hp q hq x hx h₁ h₂
      obtain ⟨hp',hs⟩ := mem_filter.mp hp
      obtain ⟨hq',_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hx,between_run_partners h hp' hq' hu hn hx (.inl hs) h₁ h₂⟩,
        hs.trans h₁⟩
  · push Not at ex
    exact ⟨S ∩ T,∅,by simp,fun _ _ _ _ _ hx _ _ => mem_inter.mpr ⟨hx,ex _ hx⟩,by simp [Solid]⟩

theorem split_run (h : d.Valid S z) (ht : d.Traced S z) :
    ∃ U V, finiteAt S z ∩ d.partners = U ∪ V ∧
      Solid (finiteAt S z) U (radial z) ∧ Solid (finiteAt S z) V (radial z) := by
  have sub : finiteAt S z ⊆ S.erase z := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he),hp⟩
  have hh := FrameGrid.strip_order h ht (same_chart z).1 sub
    (fun _ h => flat (mem_filter.mp h).2)
  rw [(same_chart z).2] at hh
  exact split_at_cut hh

theorem solid_clean (h : d.Valid S z) (sub : T ⊆ finiteAt S z ∩ d.partners)
    (hs : Solid (finiteAt S z) T (radial z)) : Clean S z (T.image (radial z)) := by
  constructor
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hp',hp''⟩ := mem_inter.mp (sub hp)
    obtain ⟨q,_,reg⟩ := h.pairs p hp''
    apply le_trans _ (card_insert_le p {q} |>.trans (by simp : ({q} : Finset Point).card + 1 ≤ 2))
    apply card_le_card
    intro x hx
    obtain ⟨hx,hn,he⟩ := mem_filter.mp hx
    have hcol := chart.slope_eq (same_chart z).1 (flat (mem_filter.mp hp').2) (flat hn)
    rw [(same_chart z).2] at hcol
    rcases (reg.mem_iff hx).mp (hcol.mp he) with eq|eq|eq
    · exact False.elim (hn (congrArg Prod.fst eq))
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr eq))
  · intro a ha b hb x hx hx' h₁ h₂
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (hs _ hp _ hq _ (mem_filter.mpr ⟨hx,hx'⟩) h₁ h₂)

#print axioms same_chart
#print axioms flat
#print axioms between_run_partners
#print axioms split_at_cut
#print axioms split_run
#print axioms solid_clean
end
end OrchardAudit86.GP.Arc
