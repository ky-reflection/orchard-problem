import Orchard.WiringBudget

/-!
# A second parity constraint when the ascent bound is sharp

Count ascents only at even-numbered slots, with slots numbered from
zero. A sharp pair move adds an ascent in each of two neighbouring
slots. A sharp triple move transfers an ascent between neighbours.
Either kind changes the parity of this second count.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Wiring

variable {α : Type} {X Y : α → ℝ} {T : Finset α} {v : ℕ → α} {k d m i j q : ℕ}

def evenSlots (m : ℕ) (X : α → ℝ) (v : ℕ → α) :=
  ∑ i ∈ range m, if i%2 = 0 then up X v i else 0

private theorem adjacent_sum {f g : ℕ → ℕ} (hj : j+1 < m)
    (he : ∀ i, i ≠ j → i ≠ j+1 → f i = g i) :
    (∑ i ∈ range m, f i) + g j + g (j+1) =
      (∑ i ∈ range m, g i) + f j + f (j+1) := by
  let H := ((range m).erase j).erase (j+1)
  have hs (u : ℕ → ℕ) :
      (∑ i ∈ range m, u i) = (∑ i ∈ H, u i) + u (j+1) + u j := by
    have h₁ : j ∈ range m := mem_range.mpr (by omega)
    have h₂ : j+1 ∈ (range m).erase j := mem_erase.mpr ⟨by omega,mem_range.mpr hj⟩
    unfold H
    rw [sum_erase_add _ _ h₂,sum_erase_add _ _ h₁]
  have hh : ∑ i ∈ H, f i = ∑ i ∈ H, g i := by
    apply sum_congr rfl
    intro i hi
    simp only [H,mem_erase] at hi
    exact he i hi.2.1 hi.1
  rw [hs f,hs g,hh]
  omega

private theorem evenSlots_step {w : ℕ → α} (hj : j+1 < m)
    (he : ∀ i, i ≠ j → i ≠ j+1 → up X w i = up X v i)
    (h₁ : up X w j ≠ up X v j) (h₂ : up X w (j+1) ≠ up X v (j+1)) :
    evenSlots m X w % 2 = (evenSlots m X v + 1) % 2 := by
  have hs := adjacent_sum (f := fun i => if i%2 = 0 then up X w i else 0)
    (g := fun i => if i%2 = 0 then up X v i else 0) hj (fun i hh hk => by rw [he i hh hk])
  have := up_le_one X w j
  have := up_le_one X v j
  have := up_le_one X w (j+1)
  have := up_le_one X v (j+1)
  unfold evenSlots
  split_ifs at hs <;> omega

theorem evenSlots_pair (h : Move (2*m) X Y v k 2)
    (hg : ascents m X (fun a => v (mirror k 2 a)) = ascents m X v + 2) :
    evenSlots m X (fun a => v (mirror k 2 a)) % 2 = (evenSlots m X v + 1) % 2 := by
  let j := k/2
  let w := fun a => v (mirror k 2 a)
  have hb := h.bound
  have hc := gain_pair h
  have he : k = 2*j+1 := by
    unfold oddCost at hc
    unfold j
    split at hc <;> omega
  have hj : j+1 < m := by omega
  have hf : ∀ i, i ≠ j → i ≠ j+1 → up X w i = up X v i :=
    fun _ _ _ => up_same v (by omega)
  have hs := adjacent_sum hj hf
  change ascents m X w = _ at hg
  unfold ascents at hg
  have := up_le_one X w j
  have := up_le_one X w (j+1)
  exact evenSlots_step (w := w) (v := v) hj hf (by omega) (by omega)

theorem evenSlots_triple (h : Move (2*m) X Y v k 3)
    (hg : ascents m X (fun a => v (mirror k 3 a)) = ascents m X v) :
    evenSlots m X (fun a => v (mirror k 3 a)) % 2 = (evenSlots m X v + 1) % 2 := by
  let j := k/2
  let w := fun a => v (mirror k 3 a)
  have hb := h.bound
  have he : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
  have hj : j+1 < m := by omega
  have hf : ∀ i, i ≠ j → i ≠ j+1 → up X w i = up X v i :=
    fun _ _ _ => up_same v (by omega)
  have hs := adjacent_sum hj hf
  change ascents m X w = _ at hg
  unfold ascents at hg
  rcases he with he|he
  · obtain ⟨hu,hw⟩ := up_reverse (i := j) h (by omega) (by omega)
    change up X w j = 0 at hw
    exact evenSlots_step (w := w) (v := v) hj hf (by omega) (by omega)
  obtain ⟨hu,hw⟩ := up_reverse (i := j+1) h (by omega) (by omega)
  change up X w (j+1) = 0 at hw
  exact evenSlots_step (w := w) (v := v) hj hf (by omega) (by omega)

theorem Schedule.sharp_parity (hs : Schedule T X Y v i j q) (ht : T.card = 2*m) :
    ∃ w, Indexed T (Before Y X) w ∧ ascents m X w ≤ ascents m X v + 2*i ∧
      (ascents m X w = ascents m X v + 2*i →
        evenSlots m X w % 2 = (evenSlots m X v + i+j) % 2) := by
  induction hs with
  | done h => exact ⟨_,h,by simp⟩
  | pair hm _ ih =>
    rw [ht] at hm
    obtain ⟨w,hw,he,hp⟩ := ih
    have := gain_pair hm
    refine ⟨w,hw,by omega,fun h => ?_⟩
    have := hp (by omega)
    have := evenSlots_pair hm (by omega)
    omega
  | triple hm _ ih =>
    rw [ht] at hm
    obtain ⟨w,hw,he,hp⟩ := ih
    have := gain_triple hm
    refine ⟨w,hw,by omega,fun h => ?_⟩
    have := hp (by omega)
    have := evenSlots_triple hm (by omega)
    omega

theorem Sortable.sharp_parity [DecidableEq α]
    (hs : Sortable T (Before Y X) (Before X Y) i j)
    (ht : T.card = 2*m) (hm : 0 < m) (hi : Separates T X Y) (hx : Twice T X) :
    ∃ w, Indexed T (Before Y X) w ∧ ascents m X w ≤ 2*i ∧
      (ascents m X w = 2*i → evenSlots m X w % 2 = (i+j) % 2) := by
  obtain ⟨v,hv⟩ := hi.indexed (card_pos.mp (by omega))
  obtain ⟨q,hq⟩ := hs.schedule (active_start T X Y) hv
  obtain ⟨w,hw,he,hp⟩ := hq.sharp_parity ht
  have hf : evenSlots m X v = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [up,hv.paired hx ht (mem_range.mp hi),lt_self_iff_false,ite_false,ite_self]
  rw [hv.start ht hx,zero_add] at he hp
  rw [hf,zero_add] at hp
  exact ⟨w,hw,he,hp⟩

theorem Indexed.evenSlots_finish (h : Indexed T (Before Y X) v) (ht : T.card = 2*m)
    (hy : Twice T Y) :
    evenSlots m X v = ∑ i ∈ range m, if i%2 = 0 then 1 else 0 := by
  apply sum_congr rfl
  intro i hi
  have he := h.paired hy ht (mem_range.mp hi)
  have hi := mem_range.mp hi
  have hb := (h.order (2*i) (by omega) (2*i+1) (by omega)).mpr (by omega)
  have hl : X (v (2*i)) < X (v (2*i+1)) := by unfold Before at hb; grind
  rw [up,ite_eq_left hl]

end Orchard.Wiring

#print axioms Orchard.Wiring.Schedule.sharp_parity
#print axioms Orchard.Wiring.Sortable.sharp_parity
