import research.phase86.GPActualPackets

/-! The nonlinear coverage loss, entirely in terms of the original point
    set and the small-trace threshold. No large-power cutoff is used. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

def seedA : ℕ := 10^60
def seedM : ℕ := 10^6*seedA
def seedL : ℕ := 10^20*seedA
def pairBill : ℕ := pairCost seedM seedL
def bill : ℕ := 32*arcK (3*seedM) pairBill

theorem all_packets (S : Finset Point) :
    ∃ (R : SlotsOf) (Q : Finset Point → Point → Finset Point), (∀ X ∈ allSupports S, Slots X (R X)) ∧
      Packets S (allSupports S) (launch S R seedM seedL) Q (3*seedM) pairBill := by
  have hs (X : Finset Point) (hx : X ∈ allSupports S) := slot_exists (mem_all.mp hx)
  choose! R hR using hs
  have ha : 10 ≤ seedA := by norm_num [seedA]
  have hy : 18*(8*(seedL+1)) ≤ seedA^2 := by norm_num [seedA,seedL]
  obtain ⟨Q,hq⟩ := get_packets (fun _ hx => mem_all.mp hx) hR ha hy
  exact ⟨R,Q,hR,hq⟩

variable {S : Finset Point} {M u : ℕ}

theorem nonlinear_cost (hspan : Dual.Spans S) (hn : 1 ≤ S.card)
    (small : ∀ X, Support S X → X.card ≤ M) (hu : 5000*seedM ≤ u) :
    u * (∑ p ∈ S, (row S (allSupports S) u p).card) ≤
      bill*(S.card*M*u + S.card^2) := by
  obtain ⟨R,Q,hR,hQ⟩ := all_packets S
  exact nonlinear_rows hspan hn hQ hR (fun X hx => small X (mem_all.mp hx))
    (by norm_num [seedM,seedA]) (by norm_num [seedM,seedL,seedA]) hu

theorem centers_cost {c : ArrangementRuns S} (hc : Input S c)
    (hn : 1 ≤ S.card) (small : ∀ X, Support S X → X.card ≤ M)
    (hu : 5000*seedM ≤ u) (h : ℕ) :
    u*(tripleLines S \ centers S u h).card ≤ (1+4*(2*h+1)) *
      (90*u*(u+h+1)*defects S + bill*(S.card*M*u + S.card^2)) := by
  obtain ⟨R,Q,hR,hQ⟩ := all_packets S
  exact centers_tail hc hn hQ hR small (by norm_num [seedM,seedA])
    (by norm_num [seedM,seedL,seedA]) hu h

theorem actual_cost (hn : 30000*budget S ≤ S.card)
    (small : ∀ X, Support S X → X.card ≤ M) (hu : 5000*seedM ≤ u) (h : ℕ) :
    u*(tripleLines S \ centers S u h).card ≤ (1+4*(2*h+1)) *
      (90*u*(u+h+1)*defects S + bill*(S.card*M*u + S.card^2)) := by
  have hb : 1 ≤ budget S := le_max_left _ _
  have hs : 0 < S.card := by omega
  obtain ⟨_,hc⟩ := input hb ((ceiling hs hb).mp le_rfl) hn
  exact centers_cost hc hs small hu h

#print axioms all_packets
#print axioms nonlinear_cost
#print axioms centers_cost
#print axioms actual_cost

end
end OrchardAudit86.GP.Arc
