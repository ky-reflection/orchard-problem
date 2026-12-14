import Orchard.SmallLeafTriangle
import Orchard.SmallDiagonal

/-!
# A common chart with three singletons

Each projection in the chart through a leaf triangle has one singleton
and every other fibre has size two. At least two of those singletons
are leaves in the original ordinary graph. No ordinary finite chord
passes through either of these two cells.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def OneSingleton (T : Finset Point) (f : Point → ℝ) (x : Point) : Prop :=
  x ∈ T ∧ ∀ y ∈ T, (T.filter fun z => f z = f y).card = if y = x then 1 else 2

variable {T : Finset Point} {f : Point → ℝ} {x y : Point}

theorem OneSingleton.unique (h : OneSingleton T f x) (hy : y ∈ T) (he : f y = f x) :
    y = x := by
  by_contra hn
  have hs := h.2 x h.1
  have ht := h.2 y hy
  rw [ite_eq_left rfl] at hs
  rw [ite_eq_right hn,he] at ht
  omega

theorem OneSingleton.remove (h : OneSingleton T f x) : Doubled (T.erase x) f := by
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have he : (T.erase x).filter (fun z => f z = f y) = T.filter (fun z => f z = f y) := by
    ext z
    simp only [mem_filter,mem_erase]
    refine ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨?_,e.1⟩,e.2⟩⟩
    intro hz
    exact hne (h.unique hy (hz ▸ e.2.symm))
  rw [he,h.2 y hy,ite_eq_right hne]

theorem OneSingleton.count (h : OneSingleton T f x) :
    2 * (T.image f).card = T.card + 1 := by
  have he : T.image f = insert (f x) ((T.erase x).image f) := by
    rw [← image_insert,insert_erase h.1]
  have hn : f x ∉ (T.erase x).image f := by
    intro he
    obtain ⟨y,hy,hy'⟩ := mem_image.mp he
    exact (mem_erase.mp hy).1 (h.unique (mem_erase.mp hy).2 hy')
  rw [he,card_insert_of_notMem hn]
  have := h.remove.count
  have := card_erase_add_one h.1
  omega

end Orchard.KM

namespace Orchard.Small
open KM

variable {S : Finset Point} {a b c p q r x y z t : Point} {u : ℝ}

theorem leaf_partner_size (hh : highLines S = ∅) (hp : p ∈ leaves S)
    (hpx : (p,x) ∈ defectPairs S) (ht : t ∈ S) (hpt : p ≠ t) :
    ((pointsOn S (line p t)).erase p).card = if t = x then 1 else 2 := by
  rw [card_erase_of_mem (mem_pointsOn.mpr ⟨(mem_filter.mp hp).1,left_mem_line _ _⟩)]
  by_cases e : t = x
  · subst t
    rw [ite_eq_left rfl,(mem_ordinaryLines.mp (defect_ordinary hpx hh)).2]
  rw [ite_eq_right e,(mem_tripleLines.mp (leaf_pair_triple hp ht hpt hpx e)).2]

theorem leaf_projection (hh : highLines S = ∅) (hp : p ∈ leaves S)
    (hpx : (p,x) ∈ defectPairs S) (hl : line p q ∈ tripleLines S) (hc : c ∉ line p q) :
    OneSingleton (off S p q) (coord p q c) x := by
  refine ⟨mem_off.mpr (triple_avoids_partner hl (left_mem_line _ _) hpx),?_⟩
  intro t ht
  rw [fibre_eq hc ht]
  obtain ⟨ht,ht'⟩ := mem_off.mp ht
  exact leaf_partner_size hh hp hpx ht (fun e => ht' (e ▸ left_mem_line p q))

theorem LeafTriangle.diagonal (h : LeafTriangle S p q r x y z) (hh : highLines S = ∅)
    (hc : c ∉ line p q) (hx : r.1 - p.1 = u * (q.1 - p.1))
    (hy : r.2 - p.2 = u * (q.2 - p.2)) :
    OneSingleton (off S p q) (KM.diagonal p q c u) z := by
  refine ⟨mem_off.mpr (triple_avoids_partner h.axis h.on_axis h.rz),?_⟩
  intro t ht
  rw [diagonal_fibre h.on_axis h.rq hc ht hx hy]
  obtain ⟨ht,ht'⟩ := mem_off.mp ht
  exact leaf_partner_size hh h.third h.rz ht (fun e => ht' (e ▸ h.on_axis))

structure ThreeDirections (S : Finset Point) (p q r x y z : Point) (u : ℝ) (m : ℕ) : Prop where
  triangle : LeafTriangle S p q r x y z
  outside : x ∈ off S p q
  nonzero : u ≠ 0
  nonunit : 1-u ≠ 0
  size : (off S p q).card = 2*m-1
  distinct : Set.InjOn (grid p q x) ↑(off S p q)
  collinear : ∀ a ∈ off S p q, ∀ b ∈ off S p q, ∀ c ∈ off S p q,
    Collinear (grid p q x a) (grid p q x b) (grid p q x c) ↔ Collinear a b c
  rows : OneSingleton (off S p q) (coord p q x) x
  columns : OneSingleton (off S p q) (coord q p x) y
  third : OneSingleton (off S p q) (diagonal p q x u) z
  row_count : ((off S p q).image (coord p q x)).card = m
  column_count : ((off S p q).image (coord q p x)).card = m
  diagonal_count : ((off S p q).image (diagonal p q x u)).card = m
  first_leaf : ∀ a ∈ (off S p q).erase x, line x a ∈ tripleLines S
  second_leaf : ∀ a ∈ (off S p q).erase y, line y a ∈ tripleLines S

theorem Surplus.directions (h : Surplus S) {m : ℕ} (hn : S.card = 2*m+2) :
    ∃ p q r x y z u, ThreeDirections S p q r x y z u m := by
  obtain ⟨p,q,r,x,y,z,h₀⟩ := h.leaf_triangle
  have hos : x ∈ off S p q :=
    mem_off.mpr (triple_avoids_partner h₀.axis (left_mem_line _ _) h₀.px)
  have hc := (mem_off.mp hos).2
  have hs := off_card S p q
  rw [(mem_tripleLines.mp h₀.axis).2, hn] at hs
  have hz := leaf_projection h.small h₀.first h₀.px h₀.axis hc
  have hl : line q p ∈ tripleLines S := by rw [flipped_line h₀.pq]; exact h₀.axis
  have hw := leaf_projection h.small h₀.second h₀.qy hl (outside_swap hc)
  rw [off_swap S q p] at hw
  obtain ⟨u,hu,hv,hx,hy⟩ := ratio_of_third h₀.pq h₀.on_axis h₀.rp h₀.rq
  have hd := h₀.diagonal h.small hc hx hy
  have := hz.count
  have := hw.count
  have := hd.count
  refine ⟨p,q,r,x,y,z,u,h₀,hos,hu,hv,by omega,grid_inj hc S,?_,hz,hw,hd,
    by omega,by omega,by omega,?_,?_⟩
  · exact fun _ ha _ hb _ hc' => grid_collinear_iff hc (mem_off.mp ha).2
      (mem_off.mp hb).2 (mem_off.mp hc').2
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    obtain ⟨ha,ha'⟩ := mem_off.mp ha
    exact leaf_pair_triple h₀.xLeaf ha hne.symm (defectPairs_symm h₀.px)
      (fun e => ha' (e.symm ▸ left_mem_line p q))
  intro a ha
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  obtain ⟨ha,ha'⟩ := mem_off.mp ha
  exact leaf_pair_triple h₀.yLeaf ha hne.symm (defectPairs_symm h₀.qy)
    (fun e => ha' (e.symm ▸ right_mem_line p q))

theorem three_directions_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    ∃ p q r x y z u, ThreeDirections S p q r x y z u 8 :=
  (surplus_18 hn ht).directions hn

theorem three_directions_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    ∃ p q r x y z u, ThreeDirections S p q r x y z u 9 :=
  (surplus_20 hn ht).directions hn

end Orchard.Small

#print axioms Orchard.Small.three_directions_18
#print axioms Orchard.Small.three_directions_20
