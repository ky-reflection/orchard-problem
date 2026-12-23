import research.translation.BandHoles
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Band

open Lemniscate
open scoped Lemniscate

def Realized (n w : ℕ) (S : Finset Point) :=
  S.card = n ∧ ∃ H, Parent H ∧ cost S H = w

theorem canonical {n w : ℕ} (hn : 27 ≤ n) (hw : 0 < w) (small : 3*w < n)
    (S : Finset Point) : Realized n w S ↔ S.card = n ∧ weight S = w := by
  constructor
  · rintro ⟨a,H,p,e⟩
    refine ⟨a,(read_model (by omega) (H := H) ⟨p,?_⟩).trans e⟩
    rw [edits_eq]; unfold cost outside holes at e; omega
  rintro ⟨a,b⟩
  unfold weight at b
  split at b
  · rename_i h
    exact ⟨a,_,(Classical.choose_spec h).1.1,b⟩
  omega

def Control (C₀ : ℕ) := ∀ {K : Curve} (o : Pt K) (B : Finset (Pt K)), B.Nonempty →
    (letI := asGroup o (medial K); CompletionClosed (star o o) B) →
    ∃ k : ℕ, k^36 ≤ C₀*B.card^17 ∧ ∀ p : Point, (gridMarks B p).card ≤ k

theorem outer {n w C₀ : ℕ} (h : Control C₀) {S : Finset Point} (hs : Realized n w S) :
    ∃ k : ℕ, k^36 ≤ C₀*(n+w)^17 ∧
      -(6*(w:ℝ)*k) ≤ shift n w (defects S) ∧
      shift n w (defects S) ≤ (w:ℝ)^2+12*w+6+6*(w:ℝ)*k := by
  obtain ⟨rfl,H,p,rfl⟩ := hs
  have b := counts S H
  obtain ⟨K,o,B,ne,cl,rfl⟩ := p
  let _ := asGroup o (medial K)
  obtain ⟨k,u,v⟩ := h o B ne cl
  let A := retained S (B.image Pt.rep)
  let R := B \ A.image (label o)
  let r := holes S (B.image Pt.rep)
  let e := outside S (B.image Pt.rep)
  have d : R.card = r := by
    unfold R A
    rw [retained_labels,sdiff_inter_self_right,hole_count]
    rfl
  have m : (missingPairs (star o o) R).card ≤ r^2 := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product,d,sq]
  rw [card_image_of_injective _ (show Function.Injective (@Pt.rep K) from fun _ _ e => Pt.ext e)] at b
  refine ⟨k,u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold cost; omega) _)),?_⟩
  obtain ⟨l,g⟩ := window S o ne cl v
  constructor
  · apply le_trans _ l
    rw [← zero_sub]
    exact sub_le_sub (Nat.cast_nonneg _) le_rfl
  apply g.trans
  unfold cost
  push_cast
  have z : ((missingPairs (star o o) R).card:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast m
  unfold R A r at z
  linarith only [z]

theorem place {B R : Finset (Pt curve)} (sub : R ⊆ B)
    (fin : ∀ x ∈ B \ R, x.rep.z = 1) (e : ℕ) :
    ∃ S : Finset Point, let H := B.image Pt.rep
      outside S H = e ∧ holes S H = R.card ∧
      B \ (retained S H).image (label O) = R := by
  let A := (B \ R).image Nested.plain
  let H := B.image Pt.rep
  have im : A.image lift = (B \ R).image Pt.rep := by
    unfold A
    rw [image_image]
    exact image_congr fun x hx => Homogeneous.ext rfl rfl (fin x hx).symm
  have ins : A.image lift ⊆ H := im ▸ image_mono _ sdiff_subset
  let T := H.image (fun X => (X.x,X.y))
  obtain ⟨E,off,ec⟩ := (Set.infinite_univ.sdiff T.finite_toSet).exists_subset_card_eq e
  have ext (x) (hx : x ∈ E) : lift x ∉ H := fun h =>
    (off hx).2 (mem_image.mpr ⟨_,h,rfl⟩)
  let S := A ∪ E
  have re : retained S H = A := by
    ext x
    constructor
    · intro h
      obtain ⟨m,n⟩ := mem_filter.mp h
      exact (mem_union.mp m).resolve_right (fun a => ext x a n)
    intro h
    exact mem_filter.mpr ⟨mem_union_left _ h,ins (mem_image_of_mem lift h)⟩
  have lab : (retained S H).image (label O) = B \ R := by
    apply Finset.image_injective (show Function.Injective (@Pt.rep curve) from fun _ _ e => Pt.ext e)
    rw [← im,← re,image_image]
    exact image_congr fun _ hx => label_rep O (retained_smooth _ _ hx)
  have eq : B \ (retained S H).image (label O) = R := by
    rw [lab]; exact Finset.sdiff_sdiff_eq_self sub
  refine ⟨S,?_,?_,eq⟩
  · rw [← ext_card,external,re]
    have ds : Disjoint E A := disjoint_left.mpr fun x hx ha => ext x hx (ins (mem_image_of_mem _ ha))
    exact (congrArg Finset.card (union_sdiff_cancel_left ds.symm)).trans ec
  · unfold H at eq
    rw [retained_labels,sdiff_inter_self_right] at eq
    exact (hole_count S O B).symm.trans (congrArg Finset.card eq)

theorem inner {C₀ n w d l e : ℕ} (h : Control C₀) (hd : 0 < d)
    (large : 6*w < n) (a : 4*l*d+3*e=n+w) (b : d+2*e ≤ w) :
    ∃ S, Realized n w S ∧ ∃ k m : ℕ, k^36 ≤ C₀*(n+w)^17 ∧
      m+d^2 = (w-2*e)^2 ∧ Window S w e m k := by
  rw [mul_assoc] at a
  have hl : 0 < l := by by_contra! z; rw [show l = 0 by omega,zero_mul] at a; omega
  obtain ⟨B,R,s,bm,rr,f,cl,rel⟩ := layers d l (w-2*e) hd hl (by omega) (by omega)
  obtain ⟨S,oe,hr,X⟩ := place s f e
  let H := B.image Pt.rep
  have y := counts S H
  unfold H at y
  rw [card_image_of_injective _ (show Function.Injective (@Pt.rep curve) from fun _ _ e => Pt.ext e),
    bm,mul_assoc,oe,hr,rr] at y
  have c : cost S H = w := by unfold cost H;rw [hr,rr,oe];omega
  have ne : B.Nonempty := card_pos.mp (by rw [bm]; positivity)
  obtain ⟨k,u,v⟩ := h O B ne cl
  have W := window S O ne cl v
  change Window S (cost S H) (outside S H) (missingPairs (star O O) (B \ (retained S H).image (label O))).card k at W
  rw [c,oe,X] at W
  exact ⟨S,⟨by omega,H,⟨curve,O,B,ne,cl,rfl⟩,c⟩,k,_,u.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [bm,mul_assoc]; omega) _)),rel,W⟩

end Spectrum.Band
end Orchard.RealRows.TheoremC
