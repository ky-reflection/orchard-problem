import research.translation.CollisionPattern
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

variable {M : ℕ} [NeZero M]

def row (R : Finset (ZMod M)) (x : ZMod M) := R.filter fun y => -(x+y) ∈ R

omit [NeZero M] in
theorem rows (R : Finset (ZMod M)) :
    (missingPairs 0 R).card + ∑ x ∈ R, (row R x).card = R.card^2 := by
  rw [card_missingPairs_eq_sum,← sum_add_distrib,sq,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x _
  unfold row missingRow
  simp only [zero_sub]
  rw [add_comm,card_filter_add_card_filter_not]

/-- The negative site contributes a-1 completions. Each of the
positive sites below a contributes two, and the others contribute none. -/
theorem successes {r a : ℕ} (p : 0 < a) (l : 2*a ≤ r) (h : 3*r < M) (odd : a%2 = 1) :
    let R := punctured M r a
    R.card = r ∧ (missingPairs 0 R).card + 3*(a-1) = r^2 := by
  let P := posPart M r a
  let b := -(a:ZMod M)
  let R := punctured M r a
  obtain ⟨nb,_,bb,two,one,_⟩ := pattern p l h odd
  obtain ⟨pc,small⟩ := positive_sizes p l h
  have size : R.card = r := (card_insert_of_notMem nb).trans pc
  have zero : row R b = P.filter (·.val < a) := by
    ext x
    rw [row,mem_filter,mem_filter]
    constructor
    · rintro ⟨hx,u⟩
      have m : x ∈ P := (mem_insert.mp hx).resolve_left (by rintro rfl; exact bb u)
      exact ⟨m,(one _ m).mp u⟩
    exact fun v => ⟨mem_insert_of_mem v.1,(one _ v.1).mpr v.2⟩
  have pos (x) (hx : x ∈ P) : (row R x).card = if x.val < a then 2 else 0 := by
    have ok := one x hx
    change -(b+x) ∈ R ↔ x.val < a at ok
    split
    · rename_i k
      have y : -(b+x) ∈ P := (mem_insert.mp (ok.mpr k)).resolve_left (by
        intro q
        apply bb
        have u : -(b+b) = x := calc
          _ = -(b+ -(b+x)) := by rw [q]
          _ = x := by abel
        rw [u]; exact mem_insert_of_mem hx)
      have ne : b ≠ -(b+x) := by intro e; apply nb; change b ∈ P; rw [e]; exact y
      have eq : row R x = {b,-(b+x)} := by
        ext z
        rw [row,mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz,m⟩
          rcases mem_insert.mp hz with e|f
          · exact Or.inl e
          have t := (two x hx z f).mp m
          have s := (two x hx _ y).mp (by rw [show -(x+ -(b+x)) = b by abel];exact mem_insert_self _ _)
          exact Or.inr (ZMod.val_injective M (by omega))
        rintro (rfl|rfl)
        · rw [add_comm x b]; exact ⟨mem_insert_self _ _,ok.mpr k⟩
        exact ⟨ok.mpr k,by rw [show -(x+ -(b+x)) = b by abel]; exact mem_insert_self _ _⟩
      rw [eq,card_pair ne]
    rename_i k
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,m⟩ := mem_filter.mp hz
    rcases mem_insert.mp hz with e|f
    · rw [e,add_comm] at m
      exact k (ok.mp m)
    have u := (two x hx z f).mp m
    have := positive.mp f
    omega
  have t := rows R
  rw [size] at t
  have s : ∑ x ∈ R, (row R x).card = 3*(a-1) := by
    change ∑ x ∈ insert b P, (row R x).card = _
    rw [sum_insert nb,zero,show (P.filter (·.val < a)).card = a-1 from small,
      sum_congr rfl pos,← sum_filter,sum_const,smul_eq_mul,small]
    omega
  rw [s] at t
  exact ⟨size,t⟩

theorem tangent_odd (c : Nat.Coprime 2 M) (R : Finset (ZMod M))
    (dis : ∀ x ∈ R, -(x+x) ∉ R) :
    ((univ \ R) \ tangentPoints 0 (univ \ R)).card = R.card := by
  let f (x : ZMod M) := -(x+x)
  have inj : Function.Injective f := by
    intro x y e
    have v := neg_injective e
    apply (unit c).mul_left_cancel
    push_cast
    rwa [two_mul,two_mul]
  have sur := Finite.surjective_of_injective inj
  apply card_bij (fun x _ => f x)
  · exact fun x hx => ((arrow _ _).mp hx).2
  · exact fun _ _ _ _ e => inj e
  intro y hy
  obtain ⟨x,rfl⟩ := sur y
  exact ⟨x,(arrow _ _).mpr ⟨fun m => dis _ m hy,hy⟩,rfl⟩

theorem punctured_counts {r a : ℕ} (p : 0 < a) (l : 2*a ≤ r) (h : 3*r < M)
    (odd : a%2 = 1) (two : Nat.Coprime 2 M) (three : Nat.Coprime 3 M) :
    Counts (punctured M r a) r (r^2-3*(a-1)) r 1 := by
  obtain ⟨size,q⟩ := successes p l h odd
  obtain ⟨_,z,_,_,_,d⟩ := pattern p l h odd
  let R := punctured M r a
  have f : flexes 0 (univ \ R) = {0} := by
    ext x
    rw [mem_flexes,mem_singleton]
    refine ⟨fun u => no_flex three u.2,?_⟩
    rintro rfl
    exact ⟨mem_sdiff.mpr ⟨mem_univ _,z⟩,by simp⟩
  exact ⟨size,by omega,(tangent_odd two R d).trans size,by rw [f,card_singleton]⟩

end Spectrum.Collision
end Orchard.RealRows.TheoremC
