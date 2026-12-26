import research.phase86.AnchorLens

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

variable {X Z : Finset ℝ} {B : ℕ} {ι : Type*}

theorem restrict_bracket {T : Finset ℝ} {x L : ℝ} (br : Bracket T Z)
    (bound : ∀ t ∈ T, |t-x| ≤ L) :
    Bracket T (Z.filter fun z => |z-x| ≤ L) := by
  intro a b h
  have eq : T.filter (fun t => max a (x-L) ≤ t ∧ t ≤ min b (x+L)) =
      T.filter (fun t => a ≤ t ∧ t ≤ b) := by
    ext t
    simp only [mem_filter,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨ht,⟨ha,_⟩,hb,_⟩
      exact ⟨ht,ha,hb⟩
    · rintro ⟨ht,ha,hb⟩
      obtain ⟨lo,hi⟩ := abs_le.mp (bound t ht)
      exact ⟨ht,⟨ha,by linarith⟩,hb,by linarith⟩
  obtain ⟨z,hz,lo,hi⟩ := br (max a (x-L)) (min b (x+L)) (by rw [eq]; exact h)
  obtain ⟨ha,hL⟩ := max_le_iff.mp lo
  obtain ⟨hb,hR⟩ := le_min_iff.mp hi
  exact ⟨z,mem_filter.mpr ⟨hz,abs_le.mpr ⟨by linarith,by linarith⟩⟩,ha,hb⟩

theorem Raw.packet_exists (p : Raw X Z B) :
    ∃ P : Packet X Z (2*B) (span B), P.R = p.R ∧ P.src ⊆ p.src.image p.w := by
  have src := p.many p.src subset_union_left p.src_size
  have tgt := p.many p.tgt subset_union_right p.tgt_size
  have pos : 0 < p.R := by have := p.bpos; have := p.rlow; omega
  have ne : (p.retained p.src).Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (pos.trans_le src))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi,eq⟩ := mem_image.mp hx
  obtain ⟨ih,ik⟩ := mem_filter.mp hi
  let L := (span B:ℝ)*p.R*p.step
  have near (U : Finset ℤ) (hu : U ⊆ p.src ∪ p.tgt) :
      ∀ y ∈ p.retained U, |y-p.w i| ≤ L := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact p.width (hu (mem_filter.mp ht).1) (mem_union_left _ ih) (mem_filter.mp ht).2 ik
  have br : Bracket (p.retained p.tgt) Z :=
    bracket_mono p.test (image_mono _ (filter_subset _ _))
  refine ⟨{
    R := p.R
    d := p.step
    ctr := p.w i
    src := p.retained p.src
    tgt := p.retained p.tgt
    marks := Z.filter fun z => |z-p.w i| ≤ L
    dpos := p.step_pos
    bpos := by have := p.bpos; omega
    rlow := by have := p.rlow; omega
    src_size := src
    tgt_size := tgt
    src_in := ?_
    mark_in := filter_subset _ _
    near_src := near p.src subset_union_left
    near_mark := fun _ h => (mem_filter.mp h).2
    sep_src := ?_
    sep_tgt := ?_
    test := restrict_bracket br (near p.tgt subset_union_right)
  }, rfl, image_mono _ (filter_subset _ _)⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact p.src_in t (mem_filter.mp ht).1
  · intro y hy z hz hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact p.source_gap (mem_filter.mp ht).1 (mem_filter.mp ht).2 z hz hn
  · intro y hy z hz hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact p.separated (mem_union_right _ (mem_filter.mp ht).1)
      (mem_union_right _ (mem_filter.mp hu).1) (mem_filter.mp ht).2
      (mem_filter.mp hu).2 (fun e => hn (congrArg p.w e))

def charge (B K : ℕ) := layerCost (2*B) (span B) K * K

/-- The whole real anchor bound. No scales, windows, or representative sets
are supplied as inputs. The source load is counted before parameter trimming. -/
theorem raw_bound (I : Finset ι) (p : ι → Raw X Z B)
    (load : ∀ x : ℝ, (I.filter fun i => x ∈ (p i).src.image (p i).w).card ≤ 6)
    (K : ℕ) (hk : 64*(2*B)*span B ≤ 2^K) :
    (∑ i ∈ I, (p i).R) ≤ charge B K * Z.card := by
  choose P hP using fun i => (p i).packet_exists
  apply le_trans (le_of_eq (sum_congr rfl (s₁ := I) (fun i _ => (hP i).1.symm)))
  refine all_scales I P (fun x => ?_) K hk
  apply le_trans _ (load x)
  exact card_le_card fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,(hP i).2 (mem_filter.mp hi).2⟩

structure Chart (X Z : Finset ℝ) (src tgt : Finset ℤ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a*d-b*c ≠ 0
  src_in : ∀ t ∈ src, hom a b c d t ∈ X
  adj : ∀ t ∈ src, Adj X (hom a b c d t) (hom a b c d (t+1)) ∧
                     Adj X (hom a b c d t) (hom a b c d (t-1))
  test : Bracket (tgt.image fun t : ℤ => hom a b c d t) Z

def Chart.w {src tgt : Finset ℤ} (ch : Chart X Z src tgt) (t : ℤ) : ℝ :=
  hom ch.a ch.b ch.c ch.d t

def Chart.makeRaw {src tgt : Finset ℤ} (ch : Chart X Z src tgt)
    (R : ℕ) (bp : 0 < B) (r : 64*B ≤ R) (hs : R ≤ B*src.card)
    (ht : R ≤ B*tgt.card) (dom : ∀ t ∈ src ∪ tgt, |t| ≤ (R:ℤ)) :
    Raw X Z B where
  R := R
  a := ch.a
  b := ch.b
  c := ch.c
  d := ch.d
  src := src
  tgt := tgt
  bpos := bp
  rlow := r
  src_size := hs
  tgt_size := ht
  dom := dom
  det := ch.det
  src_in := ch.src_in
  adj := ch.adj
  test := ch.test

theorem chart_bound (I : Finset ι) (src tgt : ι → Finset ℤ) (r : ι → ℕ)
    (ch : ∀ i : I, Chart X Z (src i) (tgt i))
    (load : ∀ x : ℝ, (I.attach.filter fun i : I => x ∈ (src i).image (ch i).w).card ≤ 6)
    (bp : 0 < B)
    (sizes : ∀ i ∈ I, 64*B ≤ r i ∧ r i ≤ B*(src i).card ∧ r i ≤ B*(tgt i).card ∧
      ∀ t ∈ src i ∪ tgt i, |t| ≤ (r i:ℤ))
    (K : ℕ) (hk : 64*(2*B)*span B ≤ 2^K) :
    (∑ i ∈ I, r i) ≤ charge B K * Z.card := by
  let p := fun i : I => (ch i).makeRaw (r i) bp (sizes i i.2).1 (sizes i i.2).2.1
    (sizes i i.2).2.2.1 (sizes i i.2).2.2.2
  rw [← sum_attach]
  exact raw_bound I.attach p load K hk

theorem charge_512 : 64*(2*10^24)*span (10^24) ≤ 2^512 := by
  rw [show 512 = 256+256 by rfl,pow_add]
  norm_num [span]

#print axioms restrict_bracket
#print axioms Raw.packet_exists
#print axioms raw_bound
#print axioms chart_bound
#print axioms charge_512

end
end OrchardAudit86.Anchor
