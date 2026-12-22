import research.translation.SecondExamples

/-! Exact support of both low-defect bands in the real affine plane. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Second
open ProjectiveCubic Lemniscate

-- Translate a cyclic group by -Q, with Q of order 3m. In these coordinates
-- the target sum is 1, even when the coset contains no flex.
theorem translated (m : ℕ) [NeZero m] (hm : 1 < m) :
    ∃ f : ZMod m → Pt curve, Function.Injective f ∧
      ∀ x y, f (1 - (x+y)) = 0 - (f x + f y) := by
  obtain ⟨P,ho,_⟩ := real_order (3*m) (by omega)
  let Q := (2:ℕ) • P
  have hQ : addOrderOf Q = 3*m := by
    unfold Q
    rw [addOrderOf_nsmul' P (by decide : 2 ≠ (0:ℕ)),ho,Nat.gcd_mul_right_left]
    omega
  have hd : addOrderOf ((3:ℕ) • Q) = m := by
    rw [addOrderOf_nsmul' Q (by decide : 3 ≠ (0:ℕ)),hQ,Nat.gcd_mul_right_left]
    omega
  let g := cyclicMap _ hd
  have hg : g 1 = (3:ℕ) • Q := by
    change (1:ZMod m).val • (3:ℕ) • Q = _
    rw [ZMod.val_one'' (by omega),one_smul]
  refine ⟨fun x => g x - Q,fun x y he => cyclic_inj hd (sub_left_inj.mp he),?_⟩
  intro x y
  dsimp only
  rw [map_sub,map_add,hg,three_nsmul]
  abel

theorem no_flex (m : ℕ) [NeZero m] (hd : 3 ∣ m) :
    (flexes 1 (univ : Finset (ZMod m))).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have h := congrArg (ZMod.castHom hd (ZMod 3)) (mem_filter.mp hx).2
  rw [map_nsmul,map_one,nsmul_eq_mul] at h
  norm_num at h
  rw [show (3:ZMod 3) = 0 by decide,zero_mul] at h
  exact absurd h (by decide)

theorem low_example (m : ℕ) [NeZero m] (hm : 1 < m) (hd : 6 ∣ m) :
    ∃ S : Finset Point, S.card+1 = m ∧
      6*triples S + 4*S.card = S.card*S.card + 1 := by
  have h₂ : (fibre 1 (univ : Finset (ZMod m)) 0).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    have he : (1:ZMod m) = x+x := sub_eq_zero.mp (mem_filter.mp hx).2
    have h := congrArg (ZMod.castHom (by omega : 2 ∣ m) (ZMod 2)) he
    rw [map_one,map_add,← two_mul] at h
    norm_num at h
    rw [show (2:ZMod 2) = 0 by decide,zero_mul] at h
    exact absurd h (by decide)
  have hε : eps (1:ZMod m) 0 = 0 := by
    have : NeZero (1:ZMod m) := ⟨by
      intro he
      have := congrArg ZMod.val he
      rw [ZMod.val_one'' (by omega),ZMod.val_zero] at this
      omega⟩
    simp [eps]
  obtain ⟨f,hf,hstep⟩ := translated m hm
  obtain ⟨S,hs,ht⟩ := exists_delete 1 f hf hstep 0
  rw [no_flex m (by omega),h₂,hε] at ht
  exact ⟨S,by rwa [ZMod.card] at hs,by omega⟩

theorem exists_full (m : ℕ) [NeZero m] (κ : ZMod m) (f : ZMod m → Pt curve)
    (hf : Function.Injective f) (hstep : ∀ x y, f (κ - (x+y)) = 0 - (f x + f y)) :
    ∃ S : Finset Point, S.card = m ∧ defects S + (flexes κ univ).card = m := by
  obtain ⟨S,g,hm,ha⟩ := place_labels κ f hstep hf univ
  have hc : CompletionClosed κ (S.image g) := ha.symm ▸ completionClosed_univ κ
  have ht := hc.card_completionPairs
  rw [← hm.count,hm.card_labels,ha] at ht
  have hs := hm.card_labels
  rw [ha,card_univ,ZMod.card] at hs
  have hp := pair_equation S
  rw [Nat.mul_sub_one] at hp
  have := Nat.le_mul_self S.card
  exact ⟨S,hs.symm,by omega⟩

theorem complete_spectrum (n d : ℕ) (hn : 1800 ≤ n) :
    (∃ S : Finset Point, S.card = n ∧ defects S = d ∧ d ≤ n) ↔
    d + Nat.gcd 3 n = n ∨ (3 ∣ n ∧ d = n) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨S,hs,he,hd⟩
    have := Rigidity.defect_values (S := S) (by omega) (by omega)
    rw [gcd_three]
    split <;> omega
  rintro (h|⟨h,hdn⟩)
  · obtain ⟨f,hf,_⟩ := arc_embedding n
    obtain ⟨S,hs,hd⟩ := exists_full n 0 f hf (by intros; simp)
    rw [cyclic_three] at hd
    exact ⟨S,hs,by omega,by omega⟩
  subst d
  obtain ⟨f,hf,hstep⟩ := translated n (by omega)
  obtain ⟨S,hs,hd⟩ := exists_full n 1 f hf hstep
  rw [no_flex n h] at hd
  exact ⟨S,hs,by omega,le_rfl⟩

-- At most four values: the optimum, the two cyclic deletions and the
-- translated example. Their overlap is decided by divisibility alone.
theorem band_attain (n t : ℕ) (hn : 14 ≤ n) (hl : n*n ≤ 6*t + 4*n)
    (hu : t ≤ target n) : ∃ S : Finset Point, S.card = n ∧ triples S = t := by
  by_cases h : t = target n
  · rw [h]
    exact attain n hn
  have : NeZero (n+1) := ⟨by omega⟩
  let c := n*n + 1 + 2*Nat.gcd 3 (n+1) + 3*(two (n+1)*1)
  have aux : (6*t + 4*n = c ∨ 6*t + 4*n + 6 = c) ∨
      (6 ∣ n+1 ∧ 6*t + 4*n = n*n + 1) := by
    have hs := scaled n (by omega)
    unfold c two
    unfold bonus at hs
    rw [gcd_three,gcd_four] at hs
    rw [gcd_three]
    split_ifs at hs ⊢ <;> omega
  rcases aux with hc|⟨hd,ht⟩
  · obtain ⟨e,he,ht⟩ : ∃ e : ℕ, (e=0 ∨ e=1) ∧ 6*t + 4*n + 6*e = c := by
      rcases hc with h'|h'
      · exact ⟨0,.inl rfl,by omega⟩
      exact ⟨1,.inr rfl,by omega⟩
    obtain ⟨S,hs,hx⟩ := product_examples (n+1) 1 (by omega) (.inl rfl) e he
    have hs' : S.card = n := by omega
    rw [hs'] at hx
    unfold c at ht
    exact ⟨S,hs',by omega⟩
  obtain ⟨S,hs,hx⟩ := low_example (n+1) (by omega) hd
  have hs' : S.card = n := by omega
  rw [hs'] at hx
  exact ⟨S,hs',by omega⟩

theorem second_spectrum (n t : ℕ) (hn : 50000 ≤ n) :
    (∃ S : Finset Point, S.card = n ∧ n < defects S ∧
      2*defects S ≤ 3*n ∧ triples S = t) ↔
    n*n ≤ 6*t + 4*n ∧ t ≤ target n := by
  have hp (S : Finset Point) (hs : S.card = n) (ht : triples S = t) :
      6*t + 2*defects S + n = n*n := by
    have he := pair_equation S
    rw [hs,ht,Nat.mul_sub_one] at he
    have := Nat.le_mul_self n
    omega
  constructor
  · rintro ⟨S,hs,hd,hu,ht⟩
    have hnc : Noncomplete S := fun hc => by
      have := (Rigidity.classification (S := S) (by omega)).mpr hc
      omega
    have he := hp S hs ht
    have h := (second_upper (S := S) (by omega) hnc).1
    rw [hs,ht] at h
    exact ⟨by omega,h⟩
  rintro ⟨hl,hu⟩
  obtain ⟨S,hs,ht⟩ := band_attain n t (by omega) hl hu
  have he := hp S hs ht
  have := scaled n (by omega)
  have := bonus_le n
  exact ⟨S,hs,by omega,by omega,ht⟩

#print axioms complete_spectrum
#print axioms second_spectrum

end Orchard.RealRows.Second
