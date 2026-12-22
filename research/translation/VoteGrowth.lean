import research.translation.VoteClosure

/-!
A local growth rule on two arrows. The angles and a global permutation
are not inputs. A path of successful comparisons generates another chain.
-/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.Gluing

variable {S A U V : Finset Point} {p a b c d z w t : Point} {D : Run}

structure Square (S U : Finset Point) (p z a b c d w : Point) : Prop where
  left : Parallel S U p z a b
  right : Parallel S U p z c d
  forward : Regular S a d w
  back : Regular S b c w
  moves : a ≠ b
  separate : a ≠ c

theorem Square.join (h : Square S U p z a b c d w) : Join S U w :=
  ⟨a,b,c,d,h.left.symm.trans h.right,h.forward,h.back,h.moves,h.separate⟩

theorem Square.swap (h : Square S U p z a b c d w) (hne : c ≠ d) :
    Square S U p z c d a b w :=
  ⟨h.right,h.left,h.back.swap,h.forward.swap,hne,h.separate.symm⟩

-- Previously certified a*c=t or b*d=t turns the new point into a
-- new arrow of exactly the same class.
theorem Square.before (h : Square S U p z a b c d w)
    (hu : U ⊆ V) (hw : w ∈ V) (ht : t ∈ V) (g : Regular S a c t) :
    Parallel S V p z w t :=
  (h.left.mono hu).trans (.bridge (hu h.left.ends.2.2.1) (hu h.left.ends.2.2.2)
    hw ht (hu h.right.ends.2.2.1) g.swap_last h.back.swap_last)

theorem Square.after (h : Square S U p z a b c d w)
    (hu : U ⊆ V) (hw : w ∈ V) (ht : t ∈ V) (g : Regular S b d t) :
    Parallel S V p z t w :=
  (h.left.mono hu).trans (.bridge (hu h.left.ends.2.2.1) (hu h.left.ends.2.2.2)
    ht hw (hu h.right.ends.2.2.2) h.forward.swap_last g.swap_last)

variable {x y r : ℕ → Point} {i j : ℕ → ℕ} {m : ℕ}

/-- A sequence of cells; each step advances one of the two inputs.
The two underlying strings need only be defined at the positions used. -/
structure Walk (S U : Finset Point) (p z : Point) (x y r : ℕ → Point)
    (i j : ℕ → ℕ) (m : ℕ) : Prop where
  cell : ∀ k, k < m → Square S U p z (x (i k)) (x (i k+1)) (y (j k)) (y (j k+1)) (r k)
  next : ∀ k, k+1 < m →
    (i (k+1) = i k+1 ∧ j (k+1) = j k) ∨ (i (k+1) = i k ∧ j (k+1) = j k+1)

def enlarge (U : Finset Point) (r : ℕ → Point) (m : ℕ) := U ∪ (range m).image r

theorem Walk.grow (h : Walk S U p z x y r i j m) (hu : Grown S A U) :
    Grown S A (enlarge U r m) := by
  apply hu.step subset_union_left
  intro v hv hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ((mem_union.mp hv).resolve_left hn)
  exact (h.cell k (mem_range.mp hk)).join

theorem Walk.links (h : Walk S U p z x y r i j m) (k : ℕ) (hk : k+1 < m) :
    Parallel S (enlarge U r m) p z (r (k+1)) (r k) := by
  have hc := h.cell k (by omega)
  have h₁ := (h.cell (k+1) hk).forward
  have h₂ := (h.cell (k+1) hk).back
  have he (l : ℕ) (ht : l < m) : r l ∈ enlarge U r m :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ht))
  apply hc.after subset_union_left (he k (by omega)) (he (k+1) hk)
  rcases h.next k hk with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rwa [hi,hj] at h₁
  · rwa [hi,hj] at h₂

-- An output collision makes the entire output word periodic, backwards
-- as well as forwards. In particular it cannot hide a transient prefix.
theorem Walk.periodic (h : Walk S U p z x y r i j m)
    (hs : Seed S a D) (hu : Grown S (D.region a) U)
    {u v : ℕ} (hl : u < v) (hv : v < m) (he : r u = r v) :
    ∀ k, k+(v-u) < m → r k = r (k+(v-u)) := by
  have hg := h.grow hu
  have hm := (h.cell 0 (by omega)).left.ends
  obtain ⟨T,_,_,ht⟩ := global_shift hs hg (mem_union_left _ hm.1) (mem_union_left _ hm.2.1)
  have hw (k : ℕ) (hk : k+1 < m) : T (r (k+1)) = r k := ht _ _ (h.links k hk)
  have back (k : ℕ) (hk : k ≤ u) : r (u-k) = r (v-k) := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      rw [← hw (u-(k+1)) (by omega),← hw (v-(k+1)) (by omega),
        show u-(k+1)+1 = u-k by omega,show v-(k+1)+1 = v-k by omega,ih (by omega)]
  intro k hk
  induction k with
  | zero => simpa using back u le_rfl
  | succ k ih =>
    apply T.injective
    rw [Nat.succ_add,hw k (by omega),hw (k+(v-u)) (by omega)]
    exact ih (by omega)

-- Closure need not be large at the start. Any proper cut that cannot
-- support a new point is a precise obstruction to this propagation.
theorem grow_to {n : ℕ}
    (expand : ∀ U, Grown S A U → U.card < n → ∃ w ∉ U, Join S U w) :
    ∃ U, Grown S A U ∧ n ≤ U.card := by
  suffices ∀ k, k ≤ n → ∃ U, Grown S A U ∧ k ≤ U.card from this n le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨A,.start,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨U,hu,hk'⟩ := ih (by omega)
    by_cases hw : k+1 ≤ U.card
    · exact ⟨U,hu,hw⟩
    obtain ⟨w,hn,hj⟩ := expand U hu (by omega)
    refine ⟨insert w U,hu.step (subset_insert _ _) ?_,by rw [card_insert_of_notMem hn]; omega⟩
    intro y hy he
    obtain rfl := (mem_insert.mp hy).resolve_right he
    exact hj

theorem full_upper (hs : Seed S a D) (hu : Grown S (D.region a) S) (hn : 17 ≤ S.card) :
    triples S ≤ formula S.card := by
  obtain ⟨C,_,hC⟩ := hs.cover hu
  exact Orchard.on_cubic_upper C.full C.noLine hn fun x hx => (mem_smoothSet.mp (hC hx)).2

#print axioms Square.before
#print axioms Square.after
#print axioms Walk.grow
#print axioms Walk.links
#print axioms Walk.periodic
#print axioms full_upper

end Orchard.RealRows.Gluing
