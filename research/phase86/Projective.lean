import research.phase86.ChartCount
import research.phase86.Raw

/-! Projective form with a determinant count on normalized homogeneous
representatives. Both the input and the recovered parent may meet infinity. -/
namespace OrchardAudit86
open Finset Orchard Orchard.Homogeneous Orchard.ProjectiveCubic Orchard.RealRows.TheoremC
open Filter Topology Chart
open scoped Classical
noncomputable section

theorem projective_stability :
    ∃ N K : ℕ, 0 < K ∧ ∀ S : Cloud, standard S → N ≤ S.card →
    K * loss S ≤ S.card^2 →
    ∃! H : Cloud, RealParent H ∧
      distance S H ≤ 1254 * max 1 ⌈(loss S : ℝ) / S.card⌉₊ := by
  obtain ⟨N,K,hK,stable⟩ := canonical
  refine ⟨N,K,hK,?_⟩
  intro S normal hn hd
  obtain ⟨u,v,c⟩ := good_chart normal
  have size := card_image_of_injOn (c.inj normal)
  have s := stable (S.image (flatten u v)) (size.symm ▸ hn)
  dsimp only at s
  have count : (linesOfSize (S.image (flatten u v)) 3).card = t₃ S := c.exact normal
  rw [count,size,c.lifted normal] at s
  obtain ⟨H,⟨parent,bound⟩,unique⟩ := s hd
  refine ⟨H.image (move (-u) (-v)),⟨parent_image u v parent,?_⟩,?_⟩
  · have e := distance_le (S.image (move u v)) H (move (-u) (-v))
    rw [back_set u v normal] at e
    exact e.trans bound
  rintro T ⟨p,t⟩
  have tp : RealParent (T.image (move u v)) := by simpa using parent_image (-u) (-v) p
  have eq := unique _ ⟨tp,(distance_le S T (move u v)).trans t⟩
  rw [← eq,back_set u v (show standard T from (real_parent_normal p).2)]

theorem projective_subquadratic {P : ℕ → Cloud}
    (std : ∀ i, standard (P i))
    (hn : Tendsto (fun i => (P i).card) atTop atTop)
    (hd : Tendsto (fun i => (loss (P i) : ℝ) / ((P i).card : ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃! H : Cloud, RealParent H ∧
      distance (P i) H ≤ 1254 * max 1 ⌈(loss (P i) : ℝ) / (P i).card⌉₊ := by
  obtain ⟨N,K,hK,f⟩ := projective_stability
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  filter_upwards [hn.eventually (eventually_ge_atTop (N+1)),
    hd.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(K:ℝ)))] with i ni di
  have p : 0 < ((P i).card:ℝ) := by exact_mod_cast (show 0 < (P i).card by omega)
  have x := (div_lt_div_iff₀ (pow_pos p 2) kp).mp di
  rw [one_mul,mul_comm] at x
  exact f _ (std i) (by omega) (by exact_mod_cast x.le)

#print axioms projective_stability
#print axioms projective_subquadratic
end
end OrchardAudit86
