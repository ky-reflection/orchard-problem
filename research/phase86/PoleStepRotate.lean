import research.phase86.PoleStepAxes
/-! Reindexing a grid by an arbitrary ordering of its central true line.
Use sum-zero parameters internally to make all permutations symmetric. -/
open Orchard Orchard.RealRows Orchard.Dual
namespace OrchardAudit86.Weave
open Finset
open scoped Classical
noncomputable section
variable {S : Finset Point} {n : ℕ}

structure Triple (S : Finset Point) (n : ℕ) where
  P : ℤ → Point
  Q : ℤ → Point
  R : ℤ → Point
  axisP : Set Point
  axisQ : Set Point
  axisR : Set Point
  p : IsLine axisP ∧ 5 ≤ (pointsOn S axisP).card ∧ ∀ i, Within n i → P i ∈ axisP
  q : IsLine axisQ ∧ 5 ≤ (pointsOn S axisQ).card ∧ ∀ i, Within n i → Q i ∈ axisQ
  r : IsLine axisR ∧ 5 ≤ (pointsOn S axisR).card ∧ ∀ i, Within n i → R i ∈ axisR
  pn : ∀ {i j}, Within n i → Within n j → i ≠ j → P i ≠ P j
  qn : ∀ {i j}, Within n i → Within n j → i ≠ j → Q i ≠ Q j
  rn : ∀ {i j}, Within n i → Within n j → i ≠ j → R i ≠ R j
  pq : ∀ {i j}, Within n i → Within n j → P i ≠ Q j
  qr : ∀ {i j}, Within n i → Within n j → Q i ≠ R j
  rp : ∀ {i j}, Within n i → Within n j → R i ≠ P j
  cell : ∀ {i j k}, Within n i → Within n j → Within n k →
    i+j+k=0 → Regular S (P i) (Q j) (R k)
  face : ∀ {i j k}, Within n i → Within n j → Within n k →
    (i+j+k=1 ∨ i+j+k= -1) → IsBase S (P i) (Q j) (R k)

namespace Triple
variable (G : Triple S n)

def rotate : Triple S n where
  P := G.Q
  Q := G.R
  R := G.P
  axisP := G.axisQ
  axisQ := G.axisR
  axisR := G.axisP
  p := G.q
  q := G.r
  r := G.p
  pn := G.qn
  qn := G.rn
  rn := G.pn
  pq := G.qr
  qr := G.rp
  rp := G.pq
  cell := by
    intro i j k hi hj hk he
    exact (G.cell hk hi hj (by omega)).swap.swap_last
  face := by
    intro i j k hi hj hk he
    obtain ⟨x,f⟩ := G.face hk hi hj (by omega)
    exact ⟨x,f.cycle⟩

def swap : Triple S n where
  P := G.Q
  Q := G.P
  R := G.R
  axisP := G.axisQ
  axisQ := G.axisP
  axisR := G.axisR
  p := G.q
  q := G.p
  r := G.r
  pn := G.qn
  qn := G.pn
  rn := G.rn
  pq := fun hi hj => (G.pq hj hi).symm
  qr := fun hi hj => (G.rp hj hi).symm
  rp := fun hi hj => (G.qr hj hi).symm
  cell := fun hi hj hk he => (G.cell hj hi hk (by omega)).swap
  face := fun hi hj hk he => (G.face hj hi hk (by omega)).swap

def hex : Hex S n where
  P := G.P
  Q := G.Q
  R := fun i => G.R (-i)
  pn := G.pn
  qn := G.qn
  rn := fun {_ _} hi hj hn => G.rn (by omega) (by omega) (by omega)
  pnq := G.pq
  pnr := fun {_ _} hi hj => (G.rp (by omega) hi).symm
  qnr := fun {_ _} hi hj => G.qr hi (by omega)
  cell := fun hi hj hk => G.cell hi hj (by omega) (by omega)
  faces := fun hi hj hj' hk hk' => ⟨G.face hi hj' (by omega) (by omega),
    G.face hi hj (by omega) (by omega)⟩

def axes : Axes G.hex :=
  ⟨G.axisP,G.axisQ,G.axisR,G.p.1,G.q.1,G.r.1,G.p.2.1,G.q.2.1,G.r.2.1,
    G.p.2.2,G.q.2.2,fun i hi => G.r.2.2 (-i) (by omega)⟩

end Triple

namespace Hex
variable (H : Hex S (n+2)) (W : Axes H)

def balanced : Triple S n where
  P := H.P
  Q := H.Q
  R := fun i => H.R (-i)
  axisP := W.X
  axisQ := W.Y
  axisR := W.Z
  p := ⟨W.lineX,W.richX,fun i hi => W.px i (by omega)⟩
  q := ⟨W.lineY,W.richY,fun i hi => W.qy i (by omega)⟩
  r := ⟨W.lineZ,W.richZ,fun i hi => W.rz (-i) (by omega)⟩
  pn := fun {_ _} hi hj hn => H.pn (by omega) (by omega) hn
  qn := fun {_ _} hi hj hn => H.qn (by omega) (by omega) hn
  rn := fun {_ _} hi hj hn => H.rn (by omega) (by omega) (by omega)
  pq := fun {_ _} hi hj => H.pnq (by omega) (by omega)
  qr := fun {_ _} hi hj => H.qnr (by omega) (by omega)
  rp := fun {_ _} hi hj => (H.pnr (by omega) (by omega)).symm
  cell := by
    intro i j k hi hj hk he
    rw [show -k=i+j by omega]
    exact H.cell (by omega) (by omega) (by omega)
  face := by
    intro i j k hi hj hk he
    rcases he with e|e
    · have hf := (H.faces (i:=i) (j:=j-1) (by omega) (by omega)
        (by omega) (by omega) (by omega)).1
      rwa [sub_add_cancel,show i+(j-1) = -k by omega] at hf
    · have hf := (H.faces (i:=i) (j:=j) (by omega) (by omega)
        (by omega) (by omega) (by omega)).2
      rwa [show i+j+1 = -k by omega] at hf

include W in
theorem ordered {p q r : Point} (hp : Regular S p q r)
    (he : line p q = line (H.P 0) (H.Q 0)) :
    ∃ H' : Hex S n, H'.P 0 = p ∧ H'.Q 0 = q ∧ H'.R 0 = r ∧ Nonempty (Axes H') := by
  let G := H.balanced W
  have ht := H.cell (zero _) (zero _) (by omega)
  rw [zero_add] at ht
  have ap := (ht.mem_iff hp.p_mem).mp (he ▸ left_mem_line p q)
  have aq := (ht.mem_iff hp.q_mem).mp (he ▸ right_mem_line p q)
  have lock (D : Triple S n) (e : D.P 0 = p) (f : D.Q 0 = q) :
      ∃ H' : Hex S n, H'.P 0 = p ∧ H'.Q 0 = q ∧ H'.R 0 = r ∧ Nonempty (Axes H') := by
    have hs := D.cell (zero _) (zero _) (zero _) (by omega)
    rw [e,f] at hs
    exact ⟨D.hex,e,f,hs.unique hp,⟨D.axes⟩⟩
  rcases ap with a|a|a <;> rcases aq with b|b|b
  · exact (hp.pq (a.trans b.symm)).elim
  · exact lock G a.symm b.symm
  · exact lock G.rotate.rotate.swap a.symm b.symm
  · exact lock G.swap a.symm b.symm
  · exact (hp.pq (a.trans b.symm)).elim
  · exact lock G.rotate a.symm b.symm
  · exact lock G.rotate.rotate a.symm b.symm
  · exact lock G.rotate.swap a.symm b.symm
  · exact (hp.pq (a.trans b.symm)).elim

end Hex
#print axioms Triple.rotate
#print axioms Triple.swap
#print axioms Triple.hex
#print axioms Triple.axes
#print axioms Hex.balanced
#print axioms Hex.ordered
end
end OrchardAudit86.Weave
