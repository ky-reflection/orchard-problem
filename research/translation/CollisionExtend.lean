import research.translation.CollisionPair
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Orchard.RealRows.TheoremC
open ProjectiveCubic
open Homogeneous (lift)
namespace Spectrum.Collision

/-- Choose a vertical fibre avoiding existing sites and parent sites.
Only finitely many heights on it are forbidden by secants. -/
theorem fresh_preserving (S : Finset Point) (H : Finset Homogeneous) :
    ∃ x : Point, x ∉ S ∧ lift x ∉ H ∧ triples (insert x S) = triples S ∧
      highLines (insert x S) = highLines S := by
  obtain ⟨u,hu⟩ := ((S.image Prod.fst) ∪ (H.image Homogeneous.x)).exists_notMem
  let height (z : Point × Point) :=
    z.1.2 + (z.2.2-z.1.2)*(u-z.1.1)/(z.2.1-z.1.1)
  obtain ⟨v,hv⟩ := (S.offDiag.image height).exists_notMem
  let x : Point := (u,v)
  have a (p : Point) (hp : p ∈ S) : u ≠ p.1 :=
    fun e => hu (mem_union_left _ (mem_image.mpr ⟨p,hp,e.symm⟩))
  have b : x ∉ S := fun h => a x h rfl
  have avoid (m : ℕ) : incidentLines S x m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨k,mem⟩ := mem_filter.mp hl
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp (mem_filter.mp k).1
    obtain ⟨hp,_,pq⟩ := mem_offDiag.mp h
    change (q.1-p.1)*(v-p.2) = (q.2-p.2)*(u-p.1) at mem
    have ne : q.1-p.1 ≠ 0 := by
      intro z
      rw [z,zero_mul] at mem
      have y := (mul_eq_zero.mp mem.symm).resolve_right (sub_ne_zero.mpr (a _ hp))
      exact pq (Prod.ext (sub_eq_zero.mp z).symm (sub_eq_zero.mp y).symm)
    apply hv
    refine mem_image.mpr ⟨(p,q),h,?_⟩
    change p.2 + (q.2-p.2)*(u-p.1)/(q.1-p.1) = v
    rw [← mem,mul_div_cancel_left₀ _ ne]
    ring
  refine ⟨x,b,fun h => hu (mem_union_right _ (mem_image.mpr ⟨lift x,h,rfl⟩)),?_,?_⟩
  · simpa only [avoid,card_empty,add_zero] using triples_insert b
  rw [highLines_insert b,avoid,union_empty]

theorem fresh (S : Finset Point) (H : Finset Homogeneous) :
    ∃ x : Point, x ∉ S ∧ lift x ∉ H ∧ triples (insert x S) = triples S := by
  obtain ⟨x,a,b,c,_⟩ := fresh_preserving S H
  exact ⟨x,a,b,c⟩

theorem extend_preserving (S : Finset Point) (H : Finset Homogeneous) (m : ℕ) :
    ∃ T : Finset Point, T.card = S.card+m ∧ triples T = triples S ∧
      cost T H = cost S H + 2*m ∧ highLines T = highLines S := by
  induction m with
  | zero => exact ⟨S,by simp⟩
  | succ m ih =>
    obtain ⟨T,n,b,c,g⟩ := ih
    obtain ⟨x,a,e,k,f⟩ := fresh_preserving T H
    have u : retained (insert x T) H = retained T H := by
      simp [retained,filter_insert,e]
    have t := card_insert_of_notMem a
    have p := parent_count (insert x T) H
    have q := parent_count T H
    rw [u] at p
    have j := counts (insert x T) H
    have y := counts T H
    refine ⟨insert x T,by omega,k.trans b,?_,f.trans g⟩
    unfold cost at c ⊢
    omega

theorem extend (S : Finset Point) (H : Finset Homogeneous) (m : ℕ) :
    ∃ T : Finset Point, T.card = S.card+m ∧ triples T = triples S ∧
      cost T H = cost S H + 2*m := by
  obtain ⟨T,n,b,c,_⟩ := extend_preserving S H m
  exact ⟨T,n,b,c⟩

theorem pure_simple {S : Finset Point} (pos : 0 < weight S) (sub : S.image lift ⊆ model S) :
    highLines S = ∅ := by
  have par : Parent (model S) := by
    unfold weight at pos
    split at pos
    · rename_i u
      rw [model,dite_eq_left u]
      exact (Classical.choose_spec u).1.1
    omega
  obtain ⟨K,o,B,_,_,e⟩ := par
  rw [e] at sub
  have inc : S ⊆ zeroSet S K.F := by
    intro x h
    have t := retained_smooth S B (mem_filter.mpr ⟨h,sub (mem_image_of_mem lift h)⟩)
    exact mem_zeroSet.mpr ⟨h,(mem_smoothSet.mp t).2.1⟩
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨line,c⟩ := mem_highLines.mp hl
  have b := (card_le_card (filter_subset_filter (· ∈ l) inc)).trans (line_bound K.noLine line)
  exact (by decide : ¬ 4 ≤ 3) (c.trans b)

/-- Extra sites can be chosen independently. Both observations gain the
same number of sites and neither acquires or loses an exact triple. -/
theorem padded_simple (k : ℕ) (hk : 3 ≤ k) (m : ℕ) :
    let w := 6*k
    let n := w*(w+1)
    ∃ S T : Finset Point, S.card = n+m ∧ T.card = n+m ∧
      (linesOfSize S 3).card = (linesOfSize T 3).card ∧
      highLines S = ∅ ∧ highLines T = ∅ ∧
      (3*(w+1+2*m)<n+m → weight S = w+2*m ∧ weight T = w+1+2*m) := by
  let w := 6*k
  let n := w*(w+1)
  have big : 18 ≤ w := by unfold w;omega
  have l : 27 ≤ n := by unfold n; nlinarith
  have a : 3*(w+1) < n := by unfold n; nlinarith
  obtain ⟨A,B,s,t,eq,u,v,_,_,sa,sb⟩ := exact_pair k hk
  obtain ⟨_,H,p,c⟩ := (Band.canonical l (show 0 < w by omega) (by omega) A).mpr ⟨s,u⟩
  obtain ⟨_,K,q,d⟩ := (Band.canonical l (Nat.succ_pos w) a B).mpr ⟨t,v⟩
  obtain ⟨S,h,y,b,hs⟩ := extend_preserving A H m
  obtain ⟨T,j,z,f,ht⟩ := extend_preserving B K m
  rw [s] at h
  rw [t] at j
  rw [c] at b
  rw [d] at f
  refine ⟨S,T,h,j,y.trans (Eq.trans eq z.symm),
    hs.trans (pure_simple (by omega) sa),ht.trans (pure_simple (by omega) sb),?_⟩
  change 3*(w+1+2*m)<n+m → _
  intro r
  exact ⟨((Band.canonical (n := n+m) (w := w+2*m) (by omega) (by omega)
    (by omega) S).mp ⟨h,H,p,b⟩).2,((Band.canonical (n := n+m) (w := w+1+2*m)
    (by omega) (by omega) r T).mp ⟨j,K,q,f⟩).2⟩

theorem padded (k : ℕ) (hk : 3 ≤ k) (m : ℕ) :
    let w := 6*k
    let n := w*(w+1)
    ∃ S T : Finset Point, S.card = n+m ∧ T.card = n+m ∧
      (linesOfSize S 3).card = (linesOfSize T 3).card ∧
      (3*(w+1+2*m)<n+m → weight S = w+2*m ∧ weight T = w+1+2*m) := by
  obtain ⟨S,T,h,j,e,_,_,r⟩ := padded_simple k hk m
  exact ⟨S,T,h,j,e,r⟩

end Spectrum.Collision
end Orchard.RealRows.TheoremC
