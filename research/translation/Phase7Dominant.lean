import research.translation.Phase7Grid
import research.translation.PConcentrate
import research.translation.PLive
import research.translation.VerticalSteps

/-!
# Dominant Pencil Extraction and Vertical Bridge (Phase 7.1B, Section 5)

Extends `Orchard.Grid.strong_member_excess` to bound the remaining members
`A.erase i`, extracts a dominant pencil without requiring disjoint colours,
and bridges directly to `Live.vertical`, `vertical_vectors`, and `vector_gap`.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Grid

/-- Extension of `strong_member_excess` bounding both the missing mass of the
dominant member and the total linear and quadratic mass of all remaining members. -/
theorem strong_member_rest {X Y : Type*} (A : Finset X) (B : Finset Y)
    (F : X → Finset Y) (ha : A.Nonempty)
    (sub : ∀ i ∈ A, F i ⊆ B)
    {d : ℕ} (cover : B.card^2 ≤ (∑ i ∈ A, (F i).card^2) + d) :
    ∃ i ∈ A,
      B.card * (B.card - (F i).card) ≤ 2 * d + totalExcess A B F 3 ∧
      B.card * (∑ j ∈ A.erase i, (F j).card) ≤ 3 * d + 2 * totalExcess A B F 3 ∧
      ∑ j ∈ A.erase i, (F j).card^2 ≤ 3 * d + 2 * totalExcess A B F 3 := by
  obtain ⟨i, hi, hdom⟩ := strong_member_excess A B F ha sub cover
  let M := ∑ j ∈ A, (F j).card
  let E := totalExcess A B F 3
  have h2 := second_moment_excess A B F 3 sub
  have hM : B.card * M ≤ B.card^2 + (d + E) := by
    change 3 * M^2 + _ ≤ 3 * B.card * M + M * M + E at h2
    nlinarith only [h2, cover, sq_nonneg ((M : ℤ) - B.card)]
  have hmi : (F i).card ≤ B.card := card_le_card (sub i hi)
  have hsum : (∑ j ∈ A.erase i, (F j).card) + (F i).card = M := by
    rw [add_comm]
    exact add_sum_erase A (fun j => (F j).card) hi
  have hrest_lin : B.card * (∑ j ∈ A.erase i, (F j).card) ≤ 3 * d + 2 * E := by
    have heq :
        B.card * (∑ j ∈ A.erase i, (F j).card) + B.card^2 =
          B.card * M + B.card * (B.card - (F i).card) := by
      have hadd : (F i).card + (B.card - (F i).card) = B.card := Nat.add_sub_of_le hmi
      calc
        B.card * (∑ j ∈ A.erase i, (F j).card) + B.card^2
            = B.card * (∑ j ∈ A.erase i, (F j).card) + B.card * ((F i).card + (B.card - (F i).card)) := by
              rw [hadd, sq]
        _ = B.card * ((∑ j ∈ A.erase i, (F j).card) + (F i).card) + B.card * (B.card - (F i).card) := by
              ring
        _ = B.card * M + B.card * (B.card - (F i).card) := by rw [hsum]
    have hle : B.card * M + B.card * (B.card - (F i).card) ≤ B.card^2 + (3 * d + 2 * E) := by
      have := Nat.add_le_add hM hdom
      omega
    omega
  have hrest_sq : ∑ j ∈ A.erase i, (F j).card^2 ≤ 3 * d + 2 * E := by
    calc
      ∑ j ∈ A.erase i, (F j).card^2
          ≤ ∑ j ∈ A.erase i, B.card * (F j).card := by
            refine sum_le_sum fun j hj => ?_
            rw [sq]
            exact Nat.mul_le_mul_right _ (card_le_card (sub j (mem_of_mem_erase hj)))
      _ = B.card * ∑ j ∈ A.erase i, (F j).card := by rw [mul_sum]
      _ ≤ 3 * d + 2 * E := hrest_lin
  exact ⟨i, hi, hdom, hrest_lin, hrest_sq⟩

#print axioms strong_member_rest

end Orchard.Grid

namespace Orchard.RealRows.TheoremC.Pencil

/-- `Live` is automatically symmetric in its last two arguments via `Run.flip`. -/
theorem Live.swap_right {S : Finset Point} {t : ℕ} {g : Rechart} {x y z : Point}
    (h : Live S t g x y z) : Live S t g x z y := by
  obtain ⟨d, i, b, c, hu, huf, hi, him, hq, hr, hlen⟩ := h
  exact ⟨d.flip, i, c, b, huf, hu, hi, him, hr, hq, hlen⟩

/-- Fully symmetric `Live` certificate: `Live` holds with each of `x, y, z` as
pivot (which implies all 6 permutations via `Live.swap_right`). -/
def SymLive (S : Finset Point) (t : ℕ) (g : Rechart) (x y z : Point) : Prop :=
  Live S t g x y z ∧ Live S t g y z x ∧ Live S t g z x y

theorem SymLive.live {S : Finset Point} {t : ℕ} {g : Rechart} {x y z : Point}
    (h : SymLive S t g x y z) : Live S t g x y z :=
  h.1

theorem SymLive.sym {S : Finset Point} {t : ℕ} {g : Rechart} {x y z : Point}
    (h : SymLive S t g x y z) : SymLive S t g y x z ∧ SymLive S t g x z y :=
  ⟨⟨h.2.1.swap_right, h.1.swap_right, h.2.2.swap_right⟩,
    ⟨h.1.swap_right, h.2.2.swap_right, h.2.1.swap_right⟩⟩

/-- Covering inequality for any family of subsets `F i ⊆ S` whose certificates
cover every triple of `T`. Does not require disjointness or `H.Nonempty`. -/
theorem dominant_pencil_cover {ι : Type*} (S : Finset Point)
    (H : Finset ι) (F : ι → Finset Point)
    {T : Triples} (Cert : ι → Triples)
    (mem : ∀ i ∈ H, ∀ x y z, Cert i x y z → x ∈ F i ∧ y ∈ F i ∧ z ∈ F i)
    (cov : ∀ x y z, T x y z → ∃ i ∈ H, Cert i x y z) :
    S.card^2 ≤ (∑ i ∈ H, (F i).card^2) + (S.card + uncovered S T) := by
  let missPairs := (S ×ˢ S).filter fun p => misses S T p.1 p.2
  have hmiss : missPairs.card = uncovered S T := by
    rw [← miss_mass]
    simp only [missPairs, card_filter, sum_product, Grid.mass]
  have hsub : S ×ˢ S ⊆ (H.biUnion fun i => F i ×ˢ F i) ∪ (S.diag ∪ missPairs) := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    by_cases heq : p.1 = p.2
    · exact mem_union_right _ (mem_union_left _ (mem_diag.mpr ⟨hx, heq⟩))
    · by_cases hex : ∃ z ∈ S, T p.1 p.2 z
      · obtain ⟨z, _, htz⟩ := hex
        obtain ⟨i, hi, hci⟩ := cov p.1 p.2 z htz
        obtain ⟨hxi, hyi, _⟩ := mem i hi p.1 p.2 z hci
        exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_product.mpr ⟨hxi, hyi⟩⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, heq, hex⟩))
  have hbi : (H.biUnion fun i => F i ×ˢ F i).card ≤ ∑ i ∈ H, (F i).card^2 := by
    refine card_biUnion_le.trans ?_
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [card_product, sq]
  calc
    S.card^2 = (S ×ˢ S).card := by rw [card_product, sq]
    _ ≤ ((H.biUnion fun i => F i ×ˢ F i) ∪ (S.diag ∪ missPairs)).card := card_le_card hsub
    _ ≤ (H.biUnion fun i => F i ×ˢ F i).card + (S.diag ∪ missPairs).card := card_union_le _ _
    _ ≤ (∑ i ∈ H, (F i).card^2) + (S.diag.card + missPairs.card) :=
          Nat.add_le_add hbi (card_union_le _ _)
    _ = (∑ i ∈ H, (F i).card^2) + (S.card + uncovered S T) := by
          rw [diag_card, hmiss]

/-- Dominant pencil extraction without disjointness of `F i`. -/
theorem dominant_pencil_extract {ι : Type*} {S : Finset Point}
    (H : Finset ι) (F : ι → Finset Point)
    (sub : ∀ i ∈ H, F i ⊆ S)
    {T : Triples} (hT : linearTriple S T)
    (Cert : ι → Triples)
    (sym : ∀ i ∈ H, ∀ x y z, Cert i x y z → Cert i y x z ∧ Cert i x z y)
    (mem : ∀ i ∈ H, ∀ x y z, Cert i x y z → x ∈ F i ∧ y ∈ F i ∧ z ∈ F i)
    (cov : ∀ x y z, T x y z → ∃ i ∈ H, Cert i x y z)
    (hne : H.Nonempty) :
    ∃ i ∈ H,
      let U : Triples := fun x y z => T x y z ∧ Cert i x y z
      linearTriple S U ∧
      (∀ x y z, U x y z → T x y z ∧ Cert i x y z) ∧
      uncovered S U ≤ 4 * uncovered S T + 3 * S.card + 2 * Grid.totalExcess H S F 3 := by
  have hcover := dominant_pencil_cover S H F Cert mem cov
  obtain ⟨i, hi, _, _, hrest⟩ := Grid.strong_member_rest H S F hne sub hcover
  refine ⟨i, hi, ?_, fun _ _ _ h => h, ?_⟩
  · rintro x y z ⟨ht, hc⟩
    obtain ⟨hr, h1, h2⟩ := hT ht
    obtain ⟨hc1, hc2⟩ := sym i hi x y z hc
    exact ⟨hr, ⟨h1, hc1⟩, ⟨h2, hc2⟩⟩
  · let U : Triples := fun x y z => T x y z ∧ Cert i x y z
    let missU := (S ×ˢ S).filter fun p => misses S U p.1 p.2
    let missT := (S ×ˢ S).filter fun p => misses S T p.1 p.2
    have hmU : missU.card = uncovered S U := by
      rw [← miss_mass]
      simp only [missU, card_filter, sum_product, Grid.mass]
    have hmT : missT.card = uncovered S T := by
      rw [← miss_mass]
      simp only [missT, card_filter, sum_product, Grid.mass]
    have hsubU : missU ⊆ missT ∪ ((H.erase i).biUnion fun j => F j ×ˢ F j) := by
      intro p hp
      obtain ⟨hpSS, hne_p, hnoU⟩ := mem_filter.mp hp
      by_cases hex : ∃ z ∈ S, T p.1 p.2 z
      · obtain ⟨z, hzS, htz⟩ := hex
        obtain ⟨j, hjH, hcj⟩ := cov p.1 p.2 z htz
        have hji : j ≠ i := by
          intro heq
          subst heq
          exact hnoU ⟨z, hzS, htz, hcj⟩
        obtain ⟨hxj, hyj, _⟩ := mem j hjH p.1 p.2 z hcj
        exact mem_union_right _
          (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hjH⟩, mem_product.mpr ⟨hxj, hyj⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hpSS, hne_p, hex⟩)
    have hbi : ((H.erase i).biUnion fun j => F j ×ˢ F j).card ≤ ∑ j ∈ H.erase i, (F j).card^2 := by
      refine card_biUnion_le.trans ?_
      refine le_of_eq (sum_congr rfl fun j _ => ?_)
      rw [card_product, sq]
    calc
      uncovered S U = missU.card := hmU.symm
      _ ≤ (missT ∪ ((H.erase i).biUnion fun j => F j ×ˢ F j)).card := card_le_card hsubU
      _ ≤ missT.card + ((H.erase i).biUnion fun j => F j ×ˢ F j).card := card_union_le _ _
      _ ≤ uncovered S T + ∑ j ∈ H.erase i, (F j).card^2 := by
            rw [hmT]
            exact Nat.add_le_add_left hbi _
      _ ≤ uncovered S T + (3 * (S.card + uncovered S T) + 2 * Grid.totalExcess H S F 3) :=
            Nat.add_le_add_left hrest _
      _ = 4 * uncovered S T + 3 * S.card + 2 * Grid.totalExcess H S F 3 := by ring

/-- Direct contradiction bridge from a family of `SymLive`-certified pencils to
`Live.vertical`, `vertical_vectors`, and `vector_gap`. Works even when `H = ∅`. -/
theorem dominant_pencil_contradiction {ι : Type*} {S : Finset Point} {t : ℕ}
    (hn : 200 ≤ S.card) (H : Finset ι) (G : ι → Rechart) (F : ι → Finset Point)
    (sub : ∀ O ∈ H, F O ⊆ S) {T : Triples} (hT : linearTriple S T)
    (cov : ∀ x y z, T x y z →
      ∃ O ∈ H, SymLive S t (G O) x y z ∧ x ∈ F O ∧ y ∈ F O ∧ z ∈ F O) :
    S.card^2 < 50000 * (4 * uncovered S T + 3 * S.card + 2 * Grid.totalExcess H S F 3) := by
  let Cert : ι → Triples := fun O x y z =>
    SymLive S t (G O) x y z ∧ x ∈ F O ∧ y ∈ F O ∧ z ∈ F O
  rcases H.eq_empty_or_nonempty with rfl | hne
  · have hcov := dominant_pencil_cover S (∅ : Finset ι) F Cert (fun _ h => (notMem_empty _ h).elim) cov
    simp only [sum_empty, zero_add] at hcov
    have hpos : 0 < S.card^2 := by nlinarith
    have hle : S.card + uncovered S T ≤
        4 * uncovered S T + 3 * S.card + 2 * Grid.totalExcess ∅ S F 3 := by omega
    nlinarith
  · obtain ⟨O, _hO, hUlin, hUsub, hUunc⟩ :=
      dominant_pencil_extract H F sub hT Cert
        (fun O _ x y z hc => by
          obtain ⟨hs, hx, hy, hz⟩ := hc
          obtain ⟨hs1, hs2⟩ := hs.sym
          exact ⟨⟨hs1, hy, hx, hz⟩, ⟨hs2, hx, hz, hy⟩⟩)
        (fun _ _ _ _ _ hc => hc.2)
        cov hne
    let U : Triples := fun x y z => T x y z ∧ Cert O x y z
    have hvert : Vertical S U :=
      Live.vertical (S := S) (t := t) (g := G O) fun x y z hu => (hUsub x y z hu).2.1.live
    have hvec : Vectors S U := vertical_vectors hUlin hvert
    have hgap : S.card^2 < 50000 * uncovered S U := vector_gap hUlin hn hvec
    exact hgap.trans_le (Nat.mul_le_mul_left 50000 hUunc)

#print axioms Live.swap_right
#print axioms SymLive.live
#print axioms SymLive.sym
#print axioms dominant_pencil_cover
#print axioms dominant_pencil_extract
#print axioms dominant_pencil_contradiction

end Orchard.RealRows.TheoremC.Pencil
