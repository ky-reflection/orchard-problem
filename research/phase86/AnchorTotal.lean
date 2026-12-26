import research.phase86.AnchorTrack

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Hole

variable {γ : Type*} {S : Finset Point} {V : Finset (Set Point)}
    {τ : ℝ} {A : Point → Point → Set Point}
    {T : Finset Pt} {blocked : View → Pt → Prop}

theorem local_slot (a : Pt) (k : Key) (t : ℤ) :
    anchor k.1 (pointAt (a,k) t) = k.2 + anchor k.1 a ∧
    indexAt k.1 (pointAt (a,k) t) = indexAt k.1 a + t := by
  have add (d : Dir) (p q : Pt) : coord d (p+q) = coord d p + coord d q := by
    cases d <;> simp only [coord,Prod.fst_add,Prod.snd_add] <;> ring
  change anchor k.1 (decode k t + a) = _ ∧ indexAt k.1 (decode k t + a) = _
  have e := read_key k t
  unfold anchor indexAt at e ⊢
  rw [add,add,e.1,e.2,add_comm t]
  exact ⟨rfl,rfl⟩

/-- Data before any box selection. A single row index fixes its anchor p
and the old partner line Q. The homogeneous track includes neighboring
labels at true sources, and the old label at an active blocked target. -/
def Rows (S : Finset Point) (V : Finset (Set Point)) (τ : ℝ)
    (A : Point → Point → Set Point) (read : Point → ℝ → γ × Pt)
    (g : γ) (T : Finset Pt) (blocked : View → Pt → Prop) : Prop :=
  ∀ v : View, ∀ j : ℤ, (∃ u ∈ T, anchor v u = j) →
    ∃ p ∈ S, ∃ Q : Set Point, IsLine Q ∧ ∃ F : Track,
      (∀ u ∈ T, anchor v u = j →
        F.TrueSource S τ p (indexAt v u) (read p) (g,u)) ∧
      (∀ u ∉ T, anchor v u = j → Supported T v u → blocked v u →
        F.TrueTarget S V A p Q (indexAt v u))

theorem derive_charts {read : Point → ℝ → γ × Pt} {g : γ}
    {D : Finset Pt} {h : ℕ} (large : 10^26 ≤ h)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (on_axis : Through S V A)
    (rows : Rows S V τ A read g T blocked) :
    FullCharts S (columns S τ) (marks S V τ) read g T D blocked h := by
  intro a _ R hr k hk
  have hR := large.trans hr.le
  have size := (lists_ready hR hk).2.1
  have ne : (source T a R k).Nonempty := by
    apply card_pos.mp
    by_contra! hn
    have he : (source T a R k).card = 0 := Nat.eq_zero_of_le_zero hn
    rw [he,mul_zero] at size
    norm_num at hR
    omega
  obtain ⟨t,ht⟩ := ne
  have init := source_info (i := (a,k)) ht
  obtain ⟨p,hp,Q,hQ,F,hs,htg⟩ := rows k.1 (k.2+anchor k.1 a)
    ⟨pointAt (a,k) t,init.2.1,(local_slot a k t).1⟩
  refine track_realized cut good prop on_axis hp hQ F (indexAt k.1 a) ⟨t,ht⟩ ?_ ?_
  · intro u hu
    rw [← (local_slot a k u).2]
    exact hs (pointAt (a,k) u) (source_info (i := (a,k)) hu).2.1 (local_slot a k u).1
  · intro u hu
    rw [← (local_slot a k u).2]
    obtain ⟨_,out,blk,sup,_⟩ := target_info (i := (a,k)) hu
    exact htg (pointAt (a,k) u) out (local_slot a k u).1 sup blk

def apCost : ℕ := 300*10^20*charge (10^24) 512

/-- The AP direction estimate with the defect-pair count in the original
Orchard point set. V is the chosen set of good true lines. -/
theorem ap_bound (G : Finset γ) (T D : γ → Finset Pt)
    (blocked : γ → View → Pt → Prop) (h : ℕ)
    (read : Point → ℝ → γ × Pt)
    (large : 10^26 ≤ h) (grid : ∀ g ∈ G, ∀ a ∈ D g, boxAt a h ⊆ T g)
    (localCharts : ∀ g ∈ G, ∀ r, APGeo.Chart (T g) (blocked g) r)
    (cut : Cut S τ) (good : V ⊆ tripleLines S)
    (prop : Propagate S V τ A) (on_axis : Through S V A)
    (rows : ∀ g ∈ G, Rows S V τ A read g (T g) (blocked g)) :
    (∑ g ∈ G, (D g).card) ≤
      apCost * (2*defects S + 6*(tripleLines S \ V).card) := by
  exact (group_bound G T D blocked h S (columns S τ) (marks S V τ) read large grid
    (fun g hg => APGeo.axis_law (localCharts g hg))
    (fun g hg => derive_charts large cut good prop on_axis (rows g hg))).trans
      (Nat.mul_le_mul_left apCost (mark_count S V τ))

#print axioms local_slot
#print axioms derive_charts
#print axioms ap_bound

end
end OrchardAudit86.Anchor
