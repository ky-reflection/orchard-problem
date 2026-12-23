import triples.orchard_incidence
import triples.orchard_scalar

/- Remove at most one row of the matrix. The remaining payment hypothesis
   uses only sizes and records. It contains no scalar weights or budget. -/
namespace OrchardIncidence
open OrchardLosses
open OrchardRange (Band Profile Term part need pay SumsFor budget)
variable {α : Type} {a w : α → Int} {C R L : List α} {n c T : Int} {b : Band}
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def Removal (C R : List α) (a : α → Int) (n : Int) (b : Band) : Prop :=
  (b.firstA = 0 ∧ C.Perm R) ∨
  (18 ≤ b.firstA ∧ 9*n < b.firstA*b.firstA ∧
      ∃ i, C.Perm (i::R) ∧ b.firstA ≤ a i)

def Bill (C : List α) (a : α → Int) (ps : List Profile) (n : Int) (b : Band) : Prop :=
  ∃ (R L : List α) (f : α → Profile), Removal C R a n b ∧ L.Sublist R ∧
    (∀ i ∈ L, f i ∈ ps ∧ (f i).a = a i ∧ a i ≤ b.top ∧ 0 < pay b (f i)) ∧
    need b n ≤ total L (fun i => pay b (f i))

theorem energy_nn (h : Certificate C a w n c T) (i : α) (hi : i ∈ C) :
    0 ≤ energy a w i :=
  Int.mul_nonneg (by have := h.positive i hi; omega) (sq_nonneg _)

theorem sharp (h : Certificate C a w n c T) (u : Int)
    (hu : 18 ≤ u) (hn : 9*n < u*u) : T < 1000*u*c := by
  have he := sum_nn C (energy_nn h)
  have hb := h.bound
  have hc := h.scale
  have hq := Int.mul_lt_mul_of_pos_right hn (Int.mul_pos hc hc)
  have hm : 0 ≤ 1000*u*c := Int.mul_nonneg (by omega) (by omega)
  apply Classical.byContradiction
  intro ht
  have hh := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt ht) hm
  have hh' := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt ht) h.nn
  have h₁ : (1000*u*c)*(1000*u*c) = 1000000*(u*u*(c*c)) := by grind
  have h₂ : 9000000*n*(c*c) = 1000000*(9*n*(c*c)) := by grind
  omega

theorem remove_cost (h : Certificate C a w n c T) (i : α) (hi : i ∈ C)
    (u : Int) (hu : 18 ≤ u) (hn : 9*n < u*u) (ha : u ≤ a i) :
    (1000*u*c-T)^2 ≤ (u-9)*energy a w i := by
  have ht := sharp h u hu hn
  have hc := h.scale
  have hz := h.nn
  have h₀ := Int.mul_le_mul_of_nonneg_right
    (show 1000*u ≤ 1000*a i by omega) (Int.le_of_lt hc)
  have hw : (a i-9)*w i = 1000*a i*c-T := by
    have := (h.values i hi).2
    omega
  have hid : (a i-9)*energy a w i = (1000*a i*c-T)^2 := by
    unfold energy
    rw [← hw]; grind
  have h₁ := Int.mul_nonneg (show 0 ≤ a i-u by omega) (show 0 ≤ u-9 by omega)
  have h₂ := Int.mul_nonneg h₁ (sq_nonneg (1000*c))
  have h₃ := Int.mul_nonneg (show 0 ≤ u-18 by omega) (show 0 ≤ 1000*c by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ (u-18)*(1000*c)+T by omega)
    (show 0 ≤ 1000*u*c-T by omega)
  have h₅ := Int.mul_nonneg (show 0 ≤ a i-u by omega) (Int.add_nonneg h₂ h₄)
  have he : (u-9)*(1000*a i*c-T)^2 - (a i-9)*(1000*u*c-T)^2 =
      (a i-u)*((a i-u)*(u-9)*(1000*c*(1000*c))+
        ((u-18)*(1000*c)+T)*(1000*u*c-T)) := by grind
  apply Int.le_of_mul_le_mul_left _ (show 0 < a i-9 by omega)
  rw [show (a i-9)*((u-9)*energy a w i) =
         (u-9)*((a i-9)*energy a w i) by grind,hid]
  omega

theorem after_removal (h : Certificate C a w n c T) (hr : Removal C R a n b) :
    R ⊆ C ∧ 9*part b*total R (energy a w) ≤ budget b n T c := by
  have hb := h.bound
  unfold budget
  rcases hr with ⟨hz,hp⟩|⟨hu,hn,i,hp,ha⟩
  · have := total_perm hp (energy a w)
    rw [ite_eq_left hz, show part b = 1 by unfold part; omega]
    exact ⟨hp.symm.subset,by omega⟩
  · refine ⟨fun j hj => hp.symm.subset (List.mem_cons_of_mem i hj),?_⟩
    have hi : i ∈ C := hp.symm.subset List.mem_cons_self
    have hm := remove_cost h i hi _ hu hn ha
    rw [ite_eq_right (show b.firstA ≠ 0 by omega), show part b = b.firstA-9 by unfold part; omega]
    rw [total_perm hp,cons_sum] at hb
    have he := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ b.firstA-9 by omega)
    rw [show (b.firstA-9)*(9*(energy a w i+total R (energy a w))+T*T) =
      9*((b.firstA-9)*energy a w i) + 9*(b.firstA-9)*total R (energy a w) +
        (b.firstA-9)*(T*T) by grind] at he
    rw [Int.mul_sub (b.firstA-9) (9000000*n*(c*c))]
    omega

theorem sublist_sum {f : α → Int} (hl : L.Sublist R) (hn : ∀ i ∈ R, 0 ≤ f i) :
    total L f ≤ total R f := by
  induction hl with
  | slnil => exact Int.le_refl _
  | cons x _ ih =>
    rw [cons_sum]
    have := hn x List.mem_cons_self
    specialize ih (fun _ hi => hn _ (List.mem_cons_of_mem x hi))
    omega
  | cons_cons x _ ih =>
    rw [cons_sum, cons_sum]
    exact Int.add_le_add_left (ih (fun _ hi => hn _ (List.mem_cons_of_mem x hi))) _

theorem sums (h : Certificate C a w n c T) {ps : List Profile}
    (hp : Bill C a ps n b) : SumsFor ps n T c b := by
  obtain ⟨R,L,f,hr,hl,hf,hneed⟩ := hp
  obtain ⟨hs,hb⟩ := after_removal h hr
  have hn : ∀ i ∈ R, 0 ≤ energy a w i := fun i hi => energy_nn h i (hs hi)
  have hq : 0 ≤ 9*part b := by unfold part; omega
  have h₁ := Int.mul_nonneg hq (sum_nn R hn)
  let row := fun i => Term.mk (f i) (9*part b*energy a w i)
  refine ⟨by omega,1,L.map row,by decide,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hmem,he,ht,hpos⟩ := hf i hi
    refine ⟨hmem,by change (f i).a ≤ _; omega,hpos,?_⟩
    have hv := (h.values i (hs (hl.subset hi))).2
    change 9*part b*1*(max 0 (1000*(f i).a*c-T))^2 ≤ ( (f i).a-9)*(9*part b*energy a w i)
    rw [he,← hv]
    unfold energy
    exact Int.le_of_eq (by grind)
  · have hu : OrchardRange.used (L.map row) = 9*part b*total L (energy a w) := by
      rw [← sum_scale]
      simp only [OrchardRange.used, List.map_map, Function.comp_def, row, total]
    rw [hu,Int.one_mul]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (sublist_sum hl hn) hq) hb
  · simpa only [OrchardRange.total, List.map_map, Function.comp_def, row, total] using hneed

/-- Use one incidence matrix for all the required profiles and prices. -/
structure Family (n : Int) where
  α : Type
  β : Type
  C : List α
  P : List β
  a : α → Int
  m : α → β → Int
  matrix : Matrix C P a m
  large : ∀ i ∈ C, 9 < a i
  size : (P.length:Int) ≤ n

def Bills (n : Int) (rows : List Profile → Band → Prop) : Prop :=
  ∃ F : Family n, ∀ ps b, rows ps b → Bill F.C F.a ps n b

theorem paid {n : Int} {rows : List Profile → Band → Prop} (h : Bills n rows) :
    ∃ T c : Int, 0 ≤ T ∧ 0 < c ∧ ∀ ps b, rows ps b → SumsFor ps n T c b := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨_,c,T,hc⟩ := certificate F.matrix F.large F.size
  exact ⟨T,c,hc.nn,hc.scale,fun ps b hb => sums hc (hF ps b hb)⟩

end OrchardIncidence
#print axioms OrchardIncidence.sums
