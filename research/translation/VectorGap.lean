import research.translation.FiniteAdditive
import Orchard.CrossTips
import Orchard.Chart

/-! Turn a single collection of signed homogeneous representatives into a
finite additive packing. All uncovered-pair counts use the original set. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC
open Homogeneous (den)
abbrev Triples := Point → Point → Point → Prop

def uncovered (S : Finset Point) (T : Triples) :=
  ∑ p ∈ S, (S.filter fun q => p ≠ q ∧ ¬ ∃ r ∈ S, T p q r).card

def linearTriple (S : Finset Point) (T : Triples) :=
  ∀ ⦃x y z⦄, T x y z → Regular S x y z ∧ T y x z ∧ T x z y

def plus (a b c : ℝ) := a+b=c ∨ a+c=b ∨ b+c=a

variable {S : Finset Point} {T : Triples}

/-- The labels do not depend on the triple. -/
theorem label_gap (ht : linearTriple S T) (hn : 200 ≤ S.card) (f : Point → ℝ)
    (hf : Set.InjOn f ↑S) (hp : ∀ p ∈ S, 0 < f p)
    (ha : ∀ x y z, T x y z → plus (f x) (f y) (f z)) :
    S.card^2 < 50000 * uncovered S T := by
  let R := fun a b c => ∃ x y z, T x y z ∧ f x = a ∧ f y = b ∧ f z = c
  have pack : Additive.Packing R := by
    constructor
    · rintro _ _ _ ⟨x,y,z,h,rfl,rfl,rfl⟩
      exact ⟨y,x,z,(ht h).2.1,rfl,rfl,rfl⟩
    · rintro _ _ _ ⟨x,y,z,h,rfl,rfl,rfl⟩
      exact ⟨x,z,y,(ht h).2.2,rfl,rfl,rfl⟩
    · rintro _ _ _ _ ⟨x,y,z,h,rfl,rfl,rfl⟩ ⟨a,b,c,g,hx,hy,rfl⟩
      have r := (ht h).1
      have s := (ht g).1
      have ex : a = x := hf s.p_mem r.p_mem hx
      have ey : b = y := hf s.q_mem r.q_mem hy
      subst a b
      exact congrArg f (r.unique s)
    · rintro _ _ _ ⟨x,y,z,h,rfl,rfl,rfl⟩
      exact ha _ _ _ h
  have eq := card_image_of_injOn hf
  have pos : ∀ a ∈ S.image f, 0 < a := by
    intro a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hp x hx
  have bound := Additive.obstruction pack pos (by omega)
  rw [eq,Additive.holes,sum_image hf] at bound
  apply bound.trans_le
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro x hx
  apply card_le_card_of_surjOn f
  intro b hb
  obtain ⟨hb,hne,habs⟩ := mem_filter.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine ⟨y,mem_filter.mpr ⟨hy,fun h => hne (congrArg f h),?_⟩,rfl⟩
  rintro ⟨z,hz,h⟩
  exact habs ⟨_,mem_image_of_mem f hz,x,y,z,h,rfl,rfl,rfl⟩

def delta (a b : Homogeneous) (s : ℝ) : Homogeneous :=
  ⟨a.x+s*b.x,a.y+s*b.y,a.z+s*b.z⟩

/-- One of the signed sums vanishes. -/
def signed (a b c : ℝ) := a+b+c=0 ∨ a+b=c ∨ a+c=b ∨ b+c=a

def Vectors (S : Finset Point) (T : Triples) :=
  ∃ f : Point → Homogeneous, (∀ p ∈ S, (f p).Valid) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ Homogeneous.Proportional (f p) (f q)) ∧
    ∀ p q r, T p q r → ∀ u v, signed ((f p).den u v) ((f q).den u v) ((f r).den u v)

private theorem absPlus {a b c : ℝ} (hs : signed a b c) : plus |a| |b| |c| := by
  unfold plus
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> rcases hs with h|h|h|h <;>
    first | left; linarith | right; left; linarith | right; right; linarith

theorem vector_gap (ht : linearTriple S T) (hn : 200 ≤ S.card) (hv : Vectors S T) :
    S.card^2 < 50000 * uncovered S T := by
  obtain ⟨f,hf,hsep,hr⟩ := hv
  let D := (S.image f) ∪ (S.offDiag ×ˢ ({(1:ℝ),-1} : Finset ℝ)).image
    (fun e => delta (f e.1.1) (f e.1.2) e.2)
  have hd : ∀ d ∈ D, d.Valid := by
    intro d he
    rcases mem_union.mp he with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact hf p hp
    obtain ⟨⟨⟨p,q⟩,s⟩,hprod,rfl⟩ := mem_image.mp h
    obtain ⟨hed,hs⟩ := mem_product.mp hprod
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hed
    have ns : s ≠ 0 := by simp at hs; rcases hs with rfl|rfl <;> norm_num
    by_contra bad
    apply hsep p hp q hq hne
    refine ⟨-s,neg_ne_zero.mpr ns,?_⟩
    simp only [Homogeneous.Valid,delta,not_or,not_not] at bad
    apply Homogeneous.ext <;> simp only [Homogeneous.scale] <;> linarith
  obtain ⟨u,v,h⟩ := Homogeneous.exists_chart (fun d : D => d.val) (fun d => hd _ d.2)
  have hden (d : Homogeneous) (he : d ∈ D) : d.den u v ≠ 0 := h ⟨d,he⟩
  apply label_gap ht hn (fun p => |(f p).den u v|)
  · intro p hp q hq he
    by_contra hne
    have ne (s : ℝ) (hs : s ∈ ({(1:ℝ),-1} : Finset ℝ)) :
        (f p).den u v + s*(f q).den u v ≠ 0 := by
      have hx := hden (delta (f p) (f q) s) (mem_union.mpr (Or.inr
        (mem_image.mpr ⟨((p,q),s),mem_product.mpr ⟨mem_offDiag.mpr ⟨hp,hq,hne⟩,hs⟩,rfl⟩)))
      simp only [den,delta] at hx ⊢
      intro e
      apply hx
      linarith
    rcases abs_eq_abs.mp he with he|he
    · exact ne (-1) (by simp) (by linarith)
    · exact ne 1 (by simp) (by linarith)
  · exact fun p hp => abs_pos.mpr (hden _ (mem_union.mpr (Or.inl (mem_image_of_mem f hp))))
  · exact fun p q r h => absPlus (hr p q r h u v)

#print axioms label_gap
#print axioms vector_gap
end Orchard.RealRows.TheoremC
