import research.translation.GNear

noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
namespace FrameGrid

variable {K L M B R : ℕ} {p x y : Point} {A : Finset Point}

private theorem contract {a b c d e f : ℝ} (h : a*d = b*c) (hg : a*f = e*c)
    (hab : |b| ≤ |a|) (ha : (L:ℝ) < |a|) (hc : |c| ≤ (L:ℝ)) (he : |e| ≤ (M:ℝ)) :
    |d| ≤ (L:ℝ) ∧ |f| ≤ (M:ℝ) := by
  have hp := lt_of_le_of_lt (Nat.cast_nonneg L) ha
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [← abs_mul,h,abs_mul]
    exact mul_le_mul hab hc (abs_nonneg _) hp.le
  · apply le_of_mul_le_mul_left _ hp
    rw [← abs_mul,hg,abs_mul,mul_comm]
    exact mul_le_mul (hc.trans ha.le) he (abs_nonneg _) hp.le

private theorem sparse_axis (A : Finset Point) (f : Point → ℝ)
    (hl : 0 < L) (hk : K ≤ R*L) (h : ∀ u ∈ A, ∃ i < K, f u = i)
    (gap : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (L:ℝ) < |f v-f u|) : A.card ≤ R := by
  let idx := fun u => ⌊f u⌋₊
  have hi (u) (hu : u ∈ A) : idx u < K ∧ f u = (idx u : ℝ) := by
    obtain ⟨i,a,b⟩ := h u hu
    simp [idx,b,a]
  rw [← card_range R]
  apply card_le_card_of_injOn (fun u => idx u/L)
  · intro u hu
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr ((hi _ hu).1.trans_le hk))
  · intro u hu v hv e
    by_contra ne
    have he := gap u hu v hv ne
    change idx u/L = idx v/L at e
    have a := Nat.div_add_mod' (idx u) L
    have b := Nat.div_add_mod' (idx v) L
    rw [e] at a
    have := Nat.mod_lt (idx u) hl
    have := Nat.mod_lt (idx v) hl
    have h1 : (idx v:ℝ) ≤ idx u + (L:ℝ) := by exact_mod_cast (show idx v ≤ idx u + L by omega)
    have h2 : (idx u:ℝ) ≤ idx v + (L:ℝ) := by exact_mod_cast (show idx u ≤ idx v + L by omega)
    rw [(hi u hu).2,(hi v hv).2] at he
    exact he.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- If a line contains two distinct points in one narrow direction
bin, either a short integral displacement detects a near line, or
the whole far subset of the line is sparse. -/
theorem line_cap {l : Set Point} (line : IsLine l) (onL : ∀ u ∈ A, u ∈ l)
    (box : ∀ u ∈ A, Box K u) (far : ∀ u ∈ A, ¬ Near L M p u)
    (hl : 0 < L) (hk : K ≤ R*L) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (area_le : |area p x (y.1-x.1) (y.2-x.2)| ≤ (M:ℝ)) : A.card ≤ R := by
  let a := y.1-x.1
  let b := y.2-x.2
  have big : (L:ℝ) < |a| ∨ (L:ℝ) < |b| := by
    by_contra! bad
    exact far _ hx (near_of_pair (box _ hx) (box _ hy) ne bad.1 bad.2 area_le)
  have rel (u) (hu : u ∈ A) : a*(u.2-x.2) = b*(u.1-x.1) := by
    have hh := onL u hu
    rw [line_unique line (onL _ hx) (onL _ hy) ne] at hh
    exact hh
  have mul (u) (hu : u ∈ A) (v) (hv : v ∈ A) :
      a*(v.2-u.2) = b*(v.1-u.1) := by linear_combination rel v hv - rel u hu
  rcases le_total |b| |a| with ha|hb
  · apply sparse_axis A Prod.fst hl hk
    · intro u hu
      obtain ⟨i,_,hi,_,e,_⟩ := box u hu
      exact ⟨i,hi,e⟩
    intro u hu v hv hne
    by_contra! bad
    have large : (L:ℝ) < |a| := big.elim id (fun e => e.trans_le ha)
    have h : a*area p x (v.1-u.1) (v.2-u.2) = area p x a b*(v.1-u.1) := by
      unfold area
      linear_combination (x.1-p.1)*mul u hu v hv
    obtain ⟨d,e⟩ := contract (mul u hu v hv) h ha large bad area_le
    exact far _ hx (near_of_pair (box _ hu) (box _ hv) hne bad d e)
  · apply sparse_axis A Prod.snd hl hk
    · intro u hu
      obtain ⟨_,j,_,hj,_,e⟩ := box u hu
      exact ⟨j,hj,e⟩
    intro u hu v hv hne
    by_contra! bad
    have large : (L:ℝ) < |b| := big.elim (fun e => e.trans_le hb) id
    have h : b*area p x (v.1-u.1) (v.2-u.2) = area p x a b*(v.2-u.2) := by
      unfold area
      linear_combination (x.2-p.2)*mul u hu v hv
    obtain ⟨d,e⟩ := contract (mul u hu v hv).symm h hb large bad area_le
    exact far _ hx (near_of_pair (box _ hu) (box _ hv) hne d bad e)

def grad (p x : Point) := (x.2-p.2)/(x.1-p.1)

structure Frame (p : Point) (A : Finset Point) (K L M B R : ℕ) : Prop where
  pivot : Box K p
  box : ∀ x ∈ A, Box K x
  far : ∀ x ∈ A, ¬ Near L M p x
  nonzero : ∀ x ∈ A, x.1-p.1 ≠ 0
  slope : ∀ x ∈ A, |grad p x| ≤ 1
  kp : 0 < K
  lp : 0 < L
  bp : 0 < B
  short : K ≤ R*L
  width : K*K ≤ B*M
  curve : 257259456*K^2 ≤ R^3

def cell (p : Point) (B : ℕ) (i : ℕ) (x : Point) := bin B (grad p x) = i

theorem component_cap (frame : Frame p A K L M B R) {U} (sub : U ⊆ A) (pc : Component U) :
    ∃ E : Finset Point, E.card ≤ R ∧ ∀ i, ((U \ E).filter (cell p B i)).card ≤ 1 := by
  by_cases h : U.card ≤ R
  · exact ⟨U,h,by simp⟩
  rcases pc with ⟨l,line,onL⟩|⟨f,shape,hf⟩
  · refine ⟨∅,by simp,?_⟩
    intro i
    rw [sdiff_empty]
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra ne
    apply h
    have a := sub hx
    have b := sub hy
    exact line_cap line onL (fun u h => frame.box u (sub h)) (fun u h => frame.far u (sub h))
      frame.lp frame.short hx hy ne (bin_area frame.bp frame.width frame.pivot
        (frame.box x a) (frame.box y b) (frame.nonzero x a) (frame.nonzero y b)
        (frame.slope x a) (frame.slope y b) (Eq.trans h1 (Eq.symm h2)))
  · have hs : U ⊆ U.filter fun x => f x.1 x.2 = 0 := fun x hx => mem_filter.mpr ⟨hx,hf x hx⟩
    have hb := (shape.trace U).lattice hs K frame.kp (fun x hx => frame.box x (sub hx))
    exact (h ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hb.trans frame.curve))).elim

theorem support_cap (frame : Frame p A K L M B R) (F : OrchardPlane.Form ℝ)
    (hn : ∃ P, ProjectiveCubic.value F P ≠ 0)
    (ha : ∀ u ∈ A, F.value u.1 u.2 = 0) :
    ∃ E : Finset Point, E.card ≤ 3*R ∧ ∀ i, ((A \ E).filter (cell p B i)).card ≤ 3 := by
  obtain ⟨U,V,W,hu,hv,hw,hc,pu,pv,pw⟩ := pieces A F hn ha
  obtain ⟨X,hX,hx⟩ := component_cap frame hu pu
  obtain ⟨Y,hY,hy⟩ := component_cap frame hv pv
  obtain ⟨Z,hZ,hz⟩ := component_cap frame hw pw
  refine ⟨X ∪ Y ∪ Z,?_,?_⟩
  · have := card_union_le X Y
    have := card_union_le (X ∪ Y) Z
    omega
  intro i
  let f := fun (A E : Finset Point) => (A \ E).filter (cell p B i)
  have sub : f A (X ∪ Y ∪ Z) ⊆ f U X ∪ f V Y ∪ f W Z := by
    intro t ht
    obtain ⟨ht,e⟩ := mem_filter.mp ht
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ht
    have hi := hc ha
    simp only [f,mem_union,mem_sdiff,mem_filter] at hi hn ⊢
    tauto
  have aux (A E : Finset Point) (h : (f A E).card ≤ 1) := h
  have := aux _ _ (hx i)
  have := aux _ _ (hy i)
  have := aux _ _ (hz i)
  have := card_union_le (f U X) (f V Y)
  have := card_union_le (f U X ∪ f V Y) (f W Z)
  apply (card_le_card sub).trans
  omega

#print axioms line_cap
#print axioms support_cap

end FrameGrid
end Orchard.RealRows.TheoremC
