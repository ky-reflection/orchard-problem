import research.translation.OrbitCuts
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

variable {s t : Finset ℝ} {a b x y : ℝ} {U : Set ℝ}

def bin (s : Finset ℝ) (x : ℝ) := (s.filter (· < x)).card

theorem clear_between (sx : x ∉ s) (sy : y ∉ s) (e : bin s x = bin s y) :
    Clear (Icc x y) s := by
  intro z hz h
  have zx : x < z := hz.1.lt_of_ne (by rintro rfl; contradiction)
  have zy : z < y := hz.2.lt_of_ne (by rintro rfl; contradiction)
  have le : s.filter (· < x) ⊆ s.filter (· < y) := fun u m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans (zx.trans zy)⟩
  have eq := eq_of_subset_of_card_le le e.ge
  have n : z ∈ s.filter (· < x) := eq.symm ▸ mem_filter.mpr ⟨h,zy⟩
  exact zx.asymm (mem_filter.mp n).2

theorem open_gap (o : IsOpen U) (m : Icc x y ⊆ U) (l : x ≤ y)
    (c : Clear (Icc x y) s) :
    ∃ a b, x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ U ∧ Clear (Set.Ioo a b) s := by
  let V := U \ (s : Set ℝ)
  have v : IsOpen V := o.sdiff (Finset.finite_toSet _).isClosed
  have sub : Icc x y ⊆ V := fun u h => ⟨m h,c u h⟩
  obtain ⟨a,r,⟨ax,xr⟩,A⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.mem_nhds (sub (left_mem_Icc.mpr l)))
  obtain ⟨q,b,⟨qy,yb⟩,B⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.mem_nhds (sub (right_mem_Icc.mpr l)))
  have all : Set.Ioo a b ⊆ V := by
    intro z hz
    rcases lt_or_ge z x with u|u
    · exact A ⟨hz.1,u.trans xr⟩
    rcases lt_or_ge y z with w|w
    · exact B ⟨qy.trans w,hz.2⟩
    exact sub ⟨u,w⟩
  exact ⟨a,b,⟨ax,l.trans_lt yb⟩,⟨ax.trans_le l,yb⟩,fun _ h => (all h).1,fun _ h => (all h).2⟩

theorem Clear.mono {J : Set ℝ} (h : Clear J s) (m : t ⊆ s) : Clear J t :=
  fun x hx n => h x hx (m n)

theorem Clear.bin_eq {J : Set ℝ} (h : Clear J s) (j : J.OrdConnected) (hx : x ∈ J)
    (hy : y ∈ J) : bin s x = bin s y := by
  unfold bin
  congr 1
  ext u
  simp only [mem_filter]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,lt_of_not_ge fun c => h _ (j.out hy hx ⟨c,b.le⟩) a⟩
  rintro ⟨a,b⟩
  exact ⟨a,lt_of_not_ge fun c => h _ (j.out hx hy ⟨c,b.le⟩) a⟩

/-- Sum a uniform estimate on each open cell, paying once for every cut. -/
theorem partition_bound (o : IsOpen U) (ord : U.OrdConnected)
    (sub : ∀ x ∈ t, x ∈ U) (s : Finset ℝ) (N : ℕ)
    (localBound : ∀ a b, Set.Ioo a b ⊆ U → Clear (Set.Ioo a b) s →
      ∀ F : Finset ℝ, F ⊆ t → (∀ x ∈ F, x ∈ Set.Ioo a b) → F.card ≤ N) :
    t.card ≤ s.card + (s.card+1)*N := by
  have k : (t \ s).card ≤ (Finset.range (s.card+1)).card * N := by
    rw [mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := bin s)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)))
    intro i _
    let F := (t \ s).filter (fun x => bin s x = i)
    change F.card ≤ N
    rcases F.eq_empty_or_nonempty with h|h
    · simp [h]
    let x := F.min' h
    let y := F.max' h
    have u := mem_filter.mp (F.min'_mem h)
    have v := mem_filter.mp (F.max'_mem h)
    have l : x ≤ y := F.le_max' _ (F.min'_mem h)
    have c := clear_between (mem_sdiff.mp u.1).2 (mem_sdiff.mp v.1).2 (u.2.trans v.2.symm)
    obtain ⟨a,b,hx,hy,e,w⟩ := open_gap o
      (ord.out (sub _ (mem_sdiff.mp u.1).1) (sub _ (mem_sdiff.mp v.1).1)) l c
    exact localBound a b e w F ((filter_subset _ _).trans sdiff_subset)
      (fun z hz => ⟨hx.1.trans_le (F.min'_le _ hz),(F.le_max' _ hz).trans_lt hy.2⟩)
  rw [card_range] at k
  have := card_sdiff_add_card_inter t s
  have := Finset.card_le_card (show t ∩ s ⊆ s from inter_subset_right)
  omega

end Orchard.ZeroCount
