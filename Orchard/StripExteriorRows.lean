import Orchard.StripRows

/-!
# Testing the extra rows against an exterior cubic

For each strip the two first rows and the partners together contribute
at most nine intersections. At equality on the partners, every extra
support point lies off the target. In the aggregate estimate only the
omissions on the target are used.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open OrchardPlane (Form)
open OrchardLosses (total)

variable {S T : Finset Point} {p x : Point} {F G : Form ℝ}

theorem Supports.ninth_excludes (hg : Supports p T G) (hf : F.full) (hl : F.noLine)
    (hp : p ∈ offSet S F) (hn : (zeroSet S F ∩ T).card = 9)
    (hx : x ∈ S) (hx' : x ∉ T) (hz : ZeroAt G x) : x ∈ offSet S F := by
  have hm : Supports p (insert x T) G := by
    refine ⟨hg.1,hg.2.1,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    exacts [hz,hg.2.2 t h]
  have hb := hm.nine (S := S) hf hl (mem_offSet.mp hp).2
  refine mem_offSet.mpr ⟨hx,?_⟩
  intro h
  have hu : insert x (zeroSet S F ∩ T) ⊆ zeroSet S F ∩ insert x T := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hm
    · exact mem_inter.mpr ⟨mem_zeroSet.mpr ⟨hx,h⟩,mem_insert_self _ _⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hm).1,mem_insert_of_mem (mem_inter.mp hm).2⟩
  have hc := (card_le_card hu).trans hb
  rw [card_insert_of_notMem (fun he => hx' (mem_inter.mp he).2),hn] at hc
  omega

namespace Run.Valid

variable {d : Run} (h : d.Valid S p)
include h

theorem row_nine (hf : F.full) (hl : F.noLine) (hp : p ∈ offSet S F) :
    (zeroSet S F ∩ d.partners).card + (zeroSet S F ∩ d.rows p).card ≤ 9 := by
  obtain ⟨G,hg,hu,hv⟩ := h.row_equation
  have hs : Supports p (d.partners ∪ d.rows p) G := by
    refine ⟨hg.1,hg.2.1,?_⟩
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · exact hg.2.2 _ ht
    · simp only [Run.rows,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      exacts [hg.2.1,hu,hv]
  have hb := hs.nine (S := S) hf hl (mem_offSet.mp hp).2
  rwa [inter_union_distrib_left,card_union_of_disjoint
    (h.row_disjoint.mono inter_subset_right inter_subset_right)] at hb

theorem ninth_rows_off (hf : F.full) (hl : F.noLine) (hp : p ∈ offSet S F)
    (hn : (zeroSet S F ∩ d.partners).card = 9) : d.rows p ⊆ offSet S F := by
  have hb := h.row_nine hf hl hp
  have hu : d.rows p ⊆ S := by
    have hm := h.five
    intro t ht
    simp only [Run.rows,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    exacts [(mem_offSet.mp hp).1,(h.plus 0 (by omega)).p_mem,(h.minus 0 (by omega)).p_mem]
  intro t ht
  refine mem_offSet.mpr ⟨hu ht,?_⟩
  intro hz
  have hh : 0 < (zeroSet S F ∩ d.rows p).card :=
    card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_zeroSet.mpr ⟨hu ht,hz⟩,ht⟩⟩
  omega

theorem ninth_outer_off {w : Point} {i : ℕ} (hf : F.full) (hl : F.noLine)
    (hp : p ∈ offSet S F) (hn : (zeroSet S F ∩ d.partners).card = 9)
    (hi : i+4 < d.m) (hw : OuterAt S d.q d.r i w) (he : w ∉ d.partners) :
    w ∈ offSet S F := by
  obtain ⟨G,hg,hu,_⟩ := h.row_equation
  apply hg.ninth_excludes hf hl hp hn hw.1.p_mem he
  exact (h.shifted i (by omega) hw.1 hw.2.1).add_p hg.2.1 hu
    (hg.2.2 _ (q_mem (by omega))) (hg.2.2 _ (q_mem (by omega)))
    (hg.2.2 _ (q_mem (by omega))) (hg.2.2 _ (r_mem (by omega)))
    (hg.2.2 _ (r_mem (by omega))) (hg.2.2 _ (r_mem (by omega)))

end Run.Valid

namespace ArrangementRuns

variable (c : ArrangementRuns S)

def rowHits (p : Point) (F : Form ℝ) : ℤ :=
  total (c.runs p) fun d => (zeroSet S F ∩ d.rows p).card

private theorem contained {L : List (Finset Point)} (h : T ∈ L) : T ⊆ System.union L := by
  induction L with
  | nil => simp at h
  | cons A L ih =>
    rw [System.union]
    rcases List.mem_cons.mp h with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem exterior_rows (hf : F.full) (hl : F.noLine) (hp : p ∈ offSet S F) :
    ((zeroSet S F).card : ℤ) + c.rowHits p F ≤
      9 * (c.system.pivot p).count + (zeroSet S F ∩ c.system.holes p).card := by
  have hs := (mem_offSet.mp hp).1
  let A := zeroSet S F ∪ (c.system.holes p \ zeroSet S F)
  have ha : A ⊆ S.erase p := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨hm,hz⟩ := mem_zeroSet.mp h
      exact mem_erase.mpr ⟨fun he => (mem_offSet.mp hp).2 (he ▸ hz),hm⟩
    · exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have he {d : Run} (hd : d ∈ c.runs p) : A ∩ d.partners = zeroSet S F ∩ d.partners := by
    apply Subset.antisymm _ (inter_subset_inter_right subset_union_left)
    intro q hq
    obtain ⟨hm,hq⟩ := mem_inter.mp hq
    refine mem_inter.mpr ⟨(mem_union.mp hm).resolve_right ?_,hq⟩
    intro h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2
      (contained (List.mem_map_of_mem (f := Run.partners) hd) hq)
  have ht := OrchardLosses.total_le (c.runs p)
    (f := fun d => ((A ∩ d.partners).card : ℤ) + (zeroSet S F ∩ d.rows p).card)
    (g := fun _ => 9) (by
      intro d hd
      rw [he hd]
      have := (c.valid _ hs d hd).row_nine hf hl hp
      omega)
  rw [OrchardLosses.total_add,OrchardLosses.total_const] at ht
  have hb := c.system.charge_subset ha
  have hd : Disjoint (zeroSet S F) (c.system.holes p \ zeroSet S F) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have ha' : A.card = (zeroSet S F).card + (c.system.holes p \ zeroSet S F).card :=
    card_union_of_disjoint hd
  have hh := card_sdiff_add_card_inter (c.system.holes p) (zeroSet S F)
  rw [inter_comm] at hh
  rw [System.holes_card,ha'] at hb
  rw [rowHits,System.count]
  simp only [system,total,List.map_map,List.length_map,Function.comp_def] at hb ht hh ⊢
  omega

end ArrangementRuns
end Orchard.RealRows

#print axioms Orchard.RealRows.Supports.ninth_excludes
#print axioms Orchard.RealRows.Run.Valid.row_nine
#print axioms Orchard.RealRows.Run.Valid.ninth_rows_off
#print axioms Orchard.RealRows.Run.Valid.ninth_outer_off
#print axioms Orchard.RealRows.ArrangementRuns.exterior_rows
