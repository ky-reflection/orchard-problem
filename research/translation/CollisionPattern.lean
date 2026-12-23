import research.translation.CollisionKernel
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

variable {M : ℕ} [NeZero M]

/-- Positive residues 1 through r except twice a. -/
def posPart (M r a : ℕ) [NeZero M] :=
  univ.filter fun x : ZMod M => 0 < x.val ∧ x.val ≤ r ∧ x.val ≠ 2*a

def punctured (M r a : ℕ) [NeZero M] :=
  insert (-(a : ZMod M)) (posPart M r a)

theorem positive {r a : ℕ} {x : ZMod M} :
    x ∈ posPart M r a ↔ 0 < x.val ∧ x.val ≤ r ∧ x.val ≠ 2*a := by
  simp [posPart]

theorem positive_sizes {r a : ℕ} (p : 0 < a) (l : 2*a ≤ r) (h : 3*r < M) :
    (posPart M r a).card+1 = r ∧ ((posPart M r a).filter (·.val < a)).card = a-1 := by
  have z : (posPart M r a).card = ((Icc 1 r).erase (2*a)).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      rw [mem_erase,mem_Icc]
      have := positive.mp hx
      omega
    · exact fun _ _ _ _ e => ZMod.val_injective _ e
    intro y hy
    rw [mem_erase,mem_Icc] at hy
    have eq := ZMod.val_natCast_of_lt (show y < M by omega)
    exact ⟨y,positive.mpr (by rw [eq];omega),eq⟩
  constructor
  · have e : 2*a ∈ Icc 1 r := mem_Icc.mpr (by omega)
    rw [z,card_erase_of_mem e,Nat.card_Icc]
    omega
  rw [← Nat.card_Ico 1 a]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact mem_Ico.mpr ⟨(positive.mp u).1,v⟩
  · exact fun _ _ _ _ e => ZMod.val_injective _ e
  intro y hy
  rw [mem_Ico] at hy
  have eq := ZMod.val_natCast_of_lt (show y < M by omega)
  exact ⟨y,mem_filter.mpr ⟨positive.mpr (by rw [eq];omega),by rw [eq];omega⟩,eq⟩

/-- With three positive inputs the sum is strictly between 0 and M.
With two negative inputs the third site would be the removed 2a. -/
theorem pattern {r a : ℕ} (p : 0 < a) (l : 2*a ≤ r) (h : 3*r < M) (odd : a%2 = 1) :
    let P := posPart M r a
    let b := -(a : ZMod M)
    let R := punctured M r a
    b ∉ P ∧ 0 ∉ R ∧ -(b+b) ∉ R ∧
    (∀ x ∈ P, ∀ y ∈ P, -(x+y) ∈ R ↔ x.val+y.val = a) ∧
    (∀ x ∈ P, -(b+x) ∈ R ↔ x.val < a) ∧
    (∀ x ∈ R, -(x+x) ∉ R) := by
  let P := posPart M r a
  let b := -(a : ZMod M)
  let R := punctured M r a
  have no (x : ZMod M) (hx : x.val ≤ r) : x ≠ b := by
    intro e
    have u : ((x.val+a:ℕ):ZMod M) = 0 := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,e]; exact neg_add_cancel _
    have v := congrArg ZMod.val u
    rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by omega : x.val+a < M)] at v
    omega
  have nb : b ∉ P := fun u => no b (positive.mp u).2.1 rfl
  have z : (0:ZMod M) ∉ R := by
    rw [show R = insert b P from rfl,mem_insert]
    exact fun m => (m.elim (no _ (by simp)) (fun u => (by simpa using (positive.mp u).1)))
  have bb : -(b+b) ∉ R := by
    have t : -(b+b) = ((2*a:ℕ):ZMod M) := by unfold b; push_cast;ring
    have v : (-(b+b)).val = 2*a := by rw [t,ZMod.val_natCast_of_lt (by omega : 2*a < M)]
    intro u
    exact ((mem_insert.mp u).elim (no _ (v.le.trans l)) (fun k => (positive.mp k).2.2 v))
  have two (x) (hx : x ∈ P) (y) (hy : y ∈ P) :
      -(x+y) ∈ R ↔ x.val+y.val = a := by
    have X := positive.mp hx
    have Y := positive.mp hy
    have t : x+y = ((x.val+y.val:ℕ):ZMod M) := by simp
    constructor
    · intro e
      rcases mem_insert.mp e with k|k
      · have v : x+y = (a : ZMod M) := neg_injective k
        rw [t] at v
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp v).eq_of_lt_of_lt (by omega) (by omega)
      have Z := positive.mp k
      have w : ((x.val+y.val+(-(x+y)).val:ℕ):ZMod M) = 0 := by simp
      have v := congrArg ZMod.val w
      rw [ZMod.val_natCast_of_lt (by omega : x.val+y.val+(-(x+y)).val < M),ZMod.val_zero] at v
      omega
    intro e
    rw [t,e]
    exact mem_insert_self _ _
  have one (x) (hx : x ∈ P) : -(b+x) ∈ R ↔ x.val < a := by
    have X := positive.mp hx
    constructor
    · intro e
      have y : -(b+x) ∈ P := (mem_insert.mp e).resolve_left (by
        intro q
        apply bb
        rw [show -(b+b) = x by calc
          _ = -(b+ -(b+x)) := by rw [q]
          _ = x := by abel]
        exact mem_insert_of_mem hx)
      have v := (two x hx _ y).mp (by rw [show -(x+ -(b+x)) = b by abel];exact mem_insert_self _ _)
      have := positive.mp y
      omega
    intro m
    have t : -(b+x) = ((a-x.val:ℕ):ZMod M) := by
      rw [Nat.cast_sub m.le,ZMod.natCast_zmod_val]; unfold b; abel
    rw [t]
    apply mem_insert_of_mem
    apply positive.mpr
    rw [ZMod.val_natCast_of_lt (by omega : a-x.val < M)]
    omega
  refine ⟨nb,z,bb,two,one,?_⟩
  intro x hx
  rcases mem_insert.mp hx with e|m
  · rw [e]; exact bb
  intro u
  have := (two x m x m).mp u
  omega

end Spectrum.Collision
end Orchard.RealRows.TheoremC
