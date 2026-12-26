import research.phase86.PacketWedge
import research.phase86.GPArcLoad
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section
variable {S T X : Finset Point} {a b p z r : Point} {k L m : ℕ}
    {D : Finset ℝ} {R : Point → ℕ}

theorem side_ne {right} (h : sameSide right z a) : a.1 ≠ z.1 := by
  unfold sameSide at h
  split at h <;> linarith

theorem halves {right} (ha : a.1 < b.1) (f : sameSide right z a) (g : sameSide right z b) :
    S.filter (inBox (radial z) a b) =
      half S a b a (radial z a) ∪ half S a b b (radial z b) := by
  ext r
  simp only [half,mem_union,mem_filter,inBox]
  by_cases h : a.1 ≤ r.1 ∧ r.1 ≤ b.1
  · have ne : r.1 ≠ z.1 := by
      unfold sameSide at f g
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] at f g <;> linarith
    rw [ray_between ne,between_split (chord ha h.1 h.2 f g),
      ray_head (side_ne f),ray_head (side_ne g),ray_foot ha.ne]
    tauto
  tauto

theorem box_bound (h : Block R X p z D m L T) (d : Clean S z D)
    (ha : a ∈ T) (hb : b ∈ T) :
    (S.filter (inBox (radial z) a b)).card ≤ 2*(L+1) := by
  let U := S.filter (inBox (radial z) a b)
  let V := U.image (radial z)
  obtain ⟨right,hr⟩ := h.side
  have ok (r : Point) (m : r ∈ U) :
      r.1 ≠ z.1 ∧ radial z r ∈ D := by
    obtain ⟨mr,l,u,w⟩ := mem_filter.mp m
    have ne : r.1 ≠ z.1 := by
      have f := hr _ ha
      have g := hr _ hb
      cases right <;> simp [sameSide] at f g <;> linarith
    refine ⟨ne,?_⟩
    rcases w with ⟨c,e⟩|⟨c,e⟩
    · exact d.full _ (h.angles a ha) _ (h.angles b hb) r mr ne c e
    exact d.full _ (h.angles b hb) _ (h.angles a ha) r mr ne c e
  have k (v) (hv : v ∈ V) : (U.filter fun r => radial z r = v).card ≤ 2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply le_trans _ (d.sparse _ (ok u hu).2)
    apply card_le_card
    intro r hr
    obtain ⟨mr,e⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp mr).1,(ok r mr).1,e⟩
  have charge := pay_const U V (radial z) 2 (fun _ m => mem_image_of_mem _ m) k
  let l := min (radial z a) (radial z b)
  let u := max (radial z a) (radial z b)
  have inc : V ∪ (D.filter fun t => t < l) ⊆ insert u (D.filter fun t => t < u) := by
    intro t ht
    rcases mem_union.mp ht with g|g
    · obtain ⟨r,m,rfl⟩ := mem_image.mp g
      have c : radial z r ≤ u := ((mem_filter.mp m).2.2.2).elim
        (fun e => e.2.trans (le_max_right _ _)) (fun e => e.2.trans (le_max_left _ _))
      rcases c.eq_or_lt with e|e
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(ok r m).2,e⟩)
    obtain ⟨ht,e⟩ := mem_filter.mp g
    exact mem_insert_of_mem (mem_filter.mpr ⟨ht,e.trans_le min_le_max⟩)
  have dis : Disjoint V (D.filter fun t => t < l) := by
    apply disjoint_left.mpr
    intro t ht m
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    apply (mem_filter.mp m).2.not_ge
    exact ((mem_filter.mp hr).2.2.2).elim (fun e => (min_le_left _ _).trans e.1)
      (fun e => (min_le_right _ _).trans e.1)
  have sz := (card_le_card inc).trans (card_insert_le _ _)
  rw [card_union_of_disjoint dis] at sz
  change V.card + angleRank D l ≤ angleRank D u + 1 at sz
  have e := h.diameter _ ha _ hb
  unfold gap at e
  change U.card ≤ _
  unfold l u at sz
  rcases le_total (radial z a) (radial z b) with j|j
  · rw [min_eq_left j,max_eq_right j] at sz
    omega
  rw [min_eq_right j,max_eq_left j] at sz
  omega

theorem universal_hull (S : Finset Point) (L : ℕ) (h : a.1 < b.1) :
    ∃ Y : Finset Point, Y.card ≤ 8*(L+1) ∧
    ∀ (T X : Finset Point) (R : Point → ℕ) (p z) D m,
      Block R X p z D m L T → Clean S z D → a ∈ T → b ∈ T →
      S.filter (inBox (radial z) a b) ⊆ Y := by
  obtain ⟨U,c,u⟩ := hull S a b a (2*(L+1))
  obtain ⟨V,d,v⟩ := hull S a b b (2*(L+1))
  refine ⟨U ∪ V,(card_union_le _ _).trans (by omega),?_⟩
  intro T X R p z D m t w ha hb
  obtain ⟨_,f⟩ := t.side
  have size := box_bound t w ha hb
  rw [halves h (f _ ha) (f _ hb)] at size ⊢
  exact union_subset_union (u _ ((card_le_card subset_union_left).trans size))
    (v _ ((card_le_card subset_union_right).trans size))

#print axioms halves
#print axioms box_bound
#print axioms universal_hull
end
end OrchardAudit86.GP.Arc
