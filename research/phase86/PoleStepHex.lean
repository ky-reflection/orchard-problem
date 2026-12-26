import research.phase86.PoleStepWeave
/-! A true triangular hexagon. The third family R uses the sum index
k=i+j (the negative of the third axial coordinate). -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section

structure Hex (S : Finset Point) (h : ℕ) where
  P : ℤ → Point
  Q : ℤ → Point
  R : ℤ → Point
  pn : ∀ {i j}, Within h i → Within h j → i ≠ j → P i ≠ P j
  qn : ∀ {i j}, Within h i → Within h j → i ≠ j → Q i ≠ Q j
  rn : ∀ {i j}, Within h i → Within h j → i ≠ j → R i ≠ R j
  pnq : ∀ {i j}, Within h i → Within h j → P i ≠ Q j
  pnr : ∀ {i j}, Within h i → Within h j → P i ≠ R j
  qnr : ∀ {i j}, Within h i → Within h j → Q i ≠ R j
  cell : ∀ {i j}, Within h i → Within h j → Within h (i+j) →
    Regular S (P i) (Q j) (R (i+j))
  faces : ∀ {i j}, Within h i → Within h j → Within h (j+1) →
    Within h (i+j) → Within h (i+j+1) →
    IsBase S (P i) (Q (j+1)) (R (i+j)) ∧ IsBase S (P i) (Q j) (R (i+j+1))

variable {S : Finset Point} {p q : Point} {h : ℕ}

theorem enlarged {i : ℤ} (hi : Within h i) : Within (h+1) i := by
  unfold Within at *
  omega

theorem zero (h : ℕ) : Within h 0 := by omega

namespace Rows
variable {seed : Arm S q p (h+1)} (D : Rows seed)

def hex : Hex S h where
  P := seed.Q
  Q := D.Q 0
  R := seed.R
  pn := fun {_ _} hi hj => seed.distinct (enlarged hi) (enlarged hj)
  qn := by
    intro i j hi hj hn
    rw [D.getQ (zero _),D.getQ (zero _)]
    exact (D.row 0 (zero _)).distinct hi hj hn
  rn := fun {_ _} hi hj => seed.other_distinct (enlarged hi) (enlarged hj)
  pnq := by
    intro i j hi hj
    rw [← D.same hi hj]
    exact (D.cell hi hj).pq
  pnr := fun {_ _} hi hj =>
    seed.inside.valid.qr_ne (seed.bound (enlarged hi)) (seed.bound (enlarged hj))
  qnr := by
    intro i j hi hj
    have he := D.sum_slot (zero _) hj (by simpa using hj)
    rw [zero_add] at he
    rw [← he,D.getQ (zero _),D.getR (zero _)]
    let L := D.row 0 (zero _)
    exact L.inside.valid.qr_ne (L.bound hi) (L.bound hj)
  cell := fun {_ _} hi hj hk => D.hexagon hi hj hk
  faces := by
    intro i j hi hj hj' hk hk'
    have he := (D.edges hi hj hj').2.2
    have hk'' : Within h (i+(j+1)) := by rw [← add_assoc]; exact hk'
    rw [D.same hi hj,D.same hi hj',D.sum_slot hi hj hk,D.sum_slot hi hj' hk'',← add_assoc] at he
    exact he

theorem hex_zero : D.hex.P 0 = p ∧ D.hex.Q 0 = q ∧ D.hex.R 0 = seed.R 0 := by
  refine ⟨seed.pivot,?_,rfl⟩
  change D.Q 0 0 = _
  rw [D.getQ (zero _),(D.row 0 (zero _)).pivot]

end Rows

theorem from_runs (hs : Spans S) (seed : Arm S q p (h+1))
    (rows : ∀ i, Within h i → Nonempty (Arm S (seed.Q i) q h)) :
    ∃ G : Hex S h, G.P 0 = p ∧ G.Q 0 = q ∧ G.R 0 = seed.R 0 := by
  obtain ⟨D,_⟩ := Rows.orient_all hs (fun i hi => (rows i hi).some)
  exact ⟨D.hex,D.hex_zero⟩

#print axioms enlarged
#print axioms zero
#print axioms Rows.hex
#print axioms Rows.hex_zero
#print axioms from_runs
end
end OrchardAudit86.Weave
