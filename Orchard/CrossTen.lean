import Orchard.CrossInterior

/-!
# Ten common originals at a transverse crossing

One pivot has two columns on either side. The other need only
have one column on either side. No second-row hypothesis of the
transverse run is used in locating the tenth point.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {p q : Point} {d e : Run} {i j k : ℕ}

def Run.hex (d : Run) (p : Point) (i : ℕ) : Finset Point :=
  [d.v,d.q i,d.r (i+1),d.r (i+2),p,d.q (i+2),d.q (i+1),d.r i,d.u].toFinset

namespace Interior

variable (h : Interior S p q d i)
include h

theorem hex_card : (d.hex p i).card = 9 := by
  rw [Run.hex,List.toFinset_card_of_nodup (h.valid.middle i h.bound).nodup]
  rfl

theorem hex_excludes (hk : k < d.m) (hki : k < i ∨ i+2 < k) : d.r k ∉ d.hex p i := by
  have hi := h.bound
  have hr := (h.valid.row_separation hk).2
  have hq (a : ℕ) (ha : a < d.m) := (h.valid.qr_ne ha hk).symm
  have hv := h.valid.r_ne hk (i := k) (j := i+1) (by omega) (by omega)
  have hu := h.valid.r_ne hk (i := k) (j := i) (by omega) (by omega)
  have hw := h.valid.r_ne hk hi (by omega)
  simp only [Run.rows,mem_insert,mem_singleton,not_or] at hr
  simp [Run.hex,hq i (by omega),hq (i+1) (by omega),hq (i+2) hi,
    hu,hv,hw,hr.1,hr.2.1,hr.2.2]

theorem hex_subset : d.hex p i ⊆ d.region p := by
  intro x hx
  have hi := h.bound
  have hp (a : ℕ) (ha : a < d.m) : d.q a ∈ d.region p :=
    mem_union_left _ (Run.q_mem ha)
  have hr (a : ℕ) (ha : a < d.m) : d.r a ∈ d.region p :=
    mem_union_left _ (Run.r_mem ha)
  simp only [Run.hex,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact hp _ (by omega) | exact hr _ (by omega)
                  | exact mem_union_right _ (by simp [Run.rows])

theorem hex_common (hs : Spans S) (g : Interior S q p e j) : d.hex p i ⊆ e.region q := by
  have h₀ := g.centered
  have he := h.regular.unique g.regular.swap
  have h₁ := g.has_tip hs h.prior.swap
  have h₂ := g.has_tip hs h.after.swap
  intro x hx
  simp only [Run.hex,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [h₂.2.1,h₁.2.2,he.symm ▸ h₀.2.2,h₂.1,h₀.2.1,h₂.2.2,h.partner.symm ▸ h₀.1,
    h₁.1,h₁.2.1]

theorem transverse_ten (hs : Spans S) (g : Interior S q p e j)
    (h₀ : 0 < i) (h₁ : i+3 < d.m) :
    10 ≤ (d.region p ∩ e.region q).card := by
  obtain ⟨t,z,hz,hz'⟩ := g.extends_one
  obtain ⟨k,hk,hki,rfl⟩ := h.takes_second hs h₀ h₁ hz.swap
  have hm : d.r k ∈ d.region p ∩ e.region q :=
    mem_inter.mpr ⟨mem_union_left _ (Run.r_mem hk),hz'⟩
  have hs' := card_le_card (insert_subset hm (subset_inter h.hex_subset (h.hex_common hs g)))
  rwa [card_insert_of_notMem (h.hex_excludes hk hki),h.hex_card] at hs'

theorem common_label (hs : Spans S) (g : Interior S q p e j)
    (h₀ : 0 < i) (h₁ : i+3 < d.m) {a : ℕ} {X Y : Label S a}
    (hx : d.region p ⊆ X.val) (hy : e.region q ⊆ Y.val) : X = Y := by
  by_contra he
  have hu := inter_card_le he
  have := (h.transverse_ten hs g h₀ h₁).trans (card_le_card (inter_subset_inter hx hy))
  omega

end Interior
end Orchard.RealRows

#print axioms Orchard.RealRows.Interior.hex_common
#print axioms Orchard.RealRows.Interior.transverse_ten
#print axioms Orchard.RealRows.Interior.common_label
