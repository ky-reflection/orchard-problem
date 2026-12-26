import research.phase86.PacketSelect
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section
variable {S T : Finset Point} {a b p : Point} {u v x y : ℝ}

def ray (p : Point) (t x : ℝ) := p.2 + (x-p.1)*t

def half (S : Finset Point) (a b p : Point) (t : ℝ) :=
  S.filter fun r => a.1 ≤ r.1 ∧ r.1 ≤ b.1 ∧
    between (ray p (radial a b) r.1) (ray p t r.1) r.2

theorem between.trans {t} (e : between x y t) (f : between x t u) : between x y u := by
  unfold between at *
  rcases e with e|e <;> rcases f with f|f <;>
    first | left; constructor <;> linarith | right; constructor <;> linarith

theorem between.along {w} (e : between x y u) :
    between (ray p x w) (ray p y w) (ray p u w) := by
  have f (i j : ℝ) (h : i ≤ j) : 0 ≤ (w-p.1) → ray p i w ≤ ray p j w :=
    fun t => add_le_add_right (mul_le_mul_of_nonneg_left h t) _
  have g (i j : ℝ) (h : i ≤ j) : w-p.1 ≤ 0 → ray p j w ≤ ray p i w :=
    fun t => add_le_add_right (mul_le_mul_of_nonpos_left h t) _
  rcases e with ⟨m,n⟩|⟨m,n⟩ <;> rcases le_total 0 (w-p.1) with h|h
  · exact .inl ⟨f _ _ m h,f _ _ n h⟩
  · exact .inr ⟨g _ _ n h,g _ _ m h⟩
  · exact .inr ⟨f _ _ m h,f _ _ n h⟩
  exact .inl ⟨g _ _ n h,g _ _ m h⟩

theorem half_mono (h : between (radial a b) v u) :
    half S a b p u ⊆ half S a b p v := by
  intro t ht
  obtain ⟨m,l,r,u'⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨m,l,r,h.along.trans u'⟩

theorem envelopes (S : Finset Point) (a b p : Point) (K : ℕ) (d : ℝ → Prop)
    (h : ∀ u v, d u → d v → between (radial a b) v u ∨ between (radial a b) u v) :
    ∃ T : Finset Point, T.card ≤ K ∧
      ∀ t, d t → (half S a b p t).card ≤ K → half S a b p t ⊆ T := by
  let F := S.powerset.filter fun X => X.card ≤ K ∧ ∃ t, d t ∧ X = half S a b p t
  by_cases e : F.Nonempty
  · obtain ⟨T,hT,k⟩ := exists_max_image F card e
    obtain ⟨_,c,u,hu,rfl⟩ := mem_filter.mp hT
    refine ⟨_,c,?_⟩
    intro t ht ct
    have m : half S a b p t ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),ct,t,ht,rfl⟩
    rcases h t u ht hu with f|f
    · exact half_mono f
    exact (eq_of_subset_of_card_le (half_mono f) (k _ m)).ge
  refine ⟨∅,by simp,?_⟩
  intro t ht ct
  exact (e ⟨half S a b p t,
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),ct,t,ht,rfl⟩⟩).elim

theorem hull (S : Finset Point) (a b p : Point) (K : ℕ) :
    ∃ T : Finset Point, T.card ≤ 2*K ∧
      ∀ t, (half S a b p t).card ≤ K → half S a b p t ⊆ T := by
  obtain ⟨U,u,f⟩ := envelopes S a b p K (fun t => radial a b ≤ t)
    (fun i j hi hj => (le_total i j).imp (fun e => .inl ⟨hi,e⟩) (fun e => .inl ⟨hj,e⟩))
  obtain ⟨V,v,g⟩ := envelopes S a b p K (fun t => t ≤ radial a b)
    (fun i j hi hj => (le_total j i).imp (fun e => .inr ⟨e,hi⟩) (fun e => .inr ⟨e,hj⟩))
  refine ⟨U ∪ V,(card_union_le U V).trans (by omega),?_⟩
  intro t h
  rcases le_total (radial a b) t with e|e
  · exact (f _ e h).trans subset_union_left
  exact (g _ e h).trans subset_union_right

#print axioms half_mono
#print axioms hull
end
end OrchardAudit86.GP.Arc
