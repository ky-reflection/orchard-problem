import research.phase86.AnchorScale

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

structure Packet (X Z : Finset ℝ) (B C : ℕ) where
  R : ℕ
  d : ℝ
  ctr : ℝ
  src : Finset ℝ
  tgt : Finset ℝ
  marks : Finset ℝ
  dpos : 0 < d
  bpos : 0 < B
  rlow : 32*B ≤ R
  src_size : R ≤ B * src.card
  tgt_size : R ≤ B * tgt.card
  src_in : src ⊆ X
  mark_in : marks ⊆ Z
  near_src : ∀ x ∈ src, |x-ctr| ≤ C * (R:ℝ) * d
  near_mark : ∀ x ∈ marks, |x-ctr| ≤ C * (R:ℝ) * d
  sep_src : ∀ x ∈ src, ∀ y ∈ X, x ≠ y → d ≤ |x-y|
  sep_tgt : ∀ x ∈ tgt, ∀ y ∈ tgt, x ≠ y → d ≤ |x-y|
  test : Bracket tgt marks

variable {X Z : Finset ℝ} {B C : ℕ}
variable (p : Packet X Z B C)

theorem packet_pos : 0 < p.R := by
  have h := p.rlow
  have b := p.bpos
  omega

theorem packet_fine {s : ℝ} (hs : 0 < s) (hd : s ≤ p.d) :
    p.R ≤ 4*B*(bins s p.marks).card := by
  have h := many_bins hs p.test
    (fun x hx y hy h => hd.trans (p.sep_tgt x hx y hy h))
  have q := p.tgt_size.trans (Nat.mul_le_mul_left B h)
  nlinarith only [q,p.rlow]

theorem packet_coarse {s : ℝ} (hs : 0 < s) (hd : p.d ≤ 2*s)
    {K : ℕ} (hk : 64*B*C ≤ 2^K) :
    8*B*(bins (s*2^K) p.marks).card ≤ p.R := by
  have diam : ∀ x ∈ p.marks, ∀ y ∈ p.marks, x-y ≤ 4*C*(p.R:ℝ)*s := by
    intro x hx y hy
    have lo := (abs_le.mp (p.near_mark y hy)).1
    have hi := (abs_le.mp (p.near_mark x hx)).2
    linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C*(p.R:ℝ))]
  have l := bins_bound (by positivity : 0 < s*2^K) (by positivity : 0 ≤ 4*C*(p.R:ℝ)*s)
      p.marks diam
  have hk' : 64*(B:ℝ)*C ≤ 2^K := by exact_mod_cast hk
  have hr : 32*(B:ℝ) ≤ p.R := by exact_mod_cast p.rlow
  suffices 8*(B:ℝ)*(bins (s*2^K) p.marks).card ≤ p.R by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s*2^K)
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (B:ℝ)),
    mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (p.R:ℝ)*s),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ s*2^K)]

theorem packet_small {s : ℝ} (hs : 0 < s) (hd : s ≤ p.d) (hd' : p.d ≤ 2*s)
    {K : ℕ} (hk : 64*B*C ≤ 2^K) :
    2 * (occupied (bins s p.marks) K).card ≤ (bins s p.marks).card := by
  rw [ascend]
  apply Nat.le_of_mul_le_mul_left _ (by have := p.bpos; omega : 0 < 4*B)
  nlinarith only [packet_coarse p hs hd' hk,packet_fine p hs hd]

theorem coarse_disjoint {U V : Finset ℤ} {K j : ℕ}
    (d : Disjoint (occupied U K) (occupied V K)) (hj : j < K) :
    Disjoint (forks (occupied U j)) (forks (occupied V j)) := by
  rw [disjoint_left] at d ⊢
  intro t hu hv
  have u : t ∈ occupied U (j+1) := (mem_filter.mp hu).1
  have v : t ∈ occupied V (j+1) := (mem_filter.mp hv).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← up_after,← up_after] at d
  have ne : (occupied {t} k).Nonempty := by
    clear d hj
    induction k with
    | zero => exact singleton_nonempty _
    | succ k ih => exact ih.image up
  obtain ⟨a,ha⟩ := ne
  exact d (up_mono (singleton_subset_iff.mpr u) k ha) (up_mono (singleton_subset_iff.mpr v) k ha)

theorem paid_near {s : ℝ} {K : ℕ} (hs : 0 < s)
    (pd : p.d ≤ 2*s) (q : Packet X Z B C) (qd : q.d ≤ 2*s) (qr : q.R ≤ p.R)
    (touch : ¬Disjoint (bins (s*2^K) p.marks) (bins (s*2^K) q.marks))
    (x : ℝ) (hx : x ∈ q.src) :
    |x-p.ctr| ≤ ((6*C+2^K:ℕ):ℝ)*p.R*s := by
  obtain ⟨z,hp,hq⟩ := not_disjoint_iff.mp touch
  obtain ⟨a,ha,he⟩ := mem_image.mp hp
  obtain ⟨b,hb,hf⟩ := mem_image.mp hq
  have hab := same_cell (by positivity : 0 < s*2^K) (hf.trans he.symm)
  have hq' : (q.R:ℝ) ≤ p.R := by exact_mod_cast qr
  have hp' : (1:ℝ) ≤ p.R := by exact_mod_cast (packet_pos p)
  have lb := q.near_mark b hb
  rw [abs_sub_comm] at lb
  have g : (C:ℝ)*q.R*q.d ≤ C*(p.R:ℝ)*(2*s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq' (by positivity)) qd q.dpos.le (by positivity)
  push_cast
  linarith only [q.near_src x hx,lb,hab,p.near_mark a ha,g,
    mul_le_mul_of_nonneg_left pd (by positivity : 0 ≤ C*(p.R:ℝ)),
    mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ s*2^K),
    abs_sub_le x q.ctr p.ctr,abs_sub_le q.ctr b p.ctr,abs_sub_le b a p.ctr]

#print axioms packet_pos
#print axioms packet_fine
#print axioms packet_coarse
#print axioms packet_small
#print axioms coarse_disjoint
#print axioms paid_near

end
end OrchardAudit86.Anchor
