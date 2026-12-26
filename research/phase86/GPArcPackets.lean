import research.phase86.GPArcData
import research.phase86.GPArcRank
import Mathlib.Tactic.Choose
namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical
noncomputable section

variable {S : Finset Point} {F G : Finset (Finset Point)}
variable {start : Finset Point → Finset Point} {Q : Finset Point → Point → Finset Point}
variable {A P : ℕ}

theorem origin_mem {e : Finset Point × Point} :
    e ∈ origins F start ↔ e.1 ∈ F ∧ e.2 ∈ start e.1 := by
  rcases e with ⟨X,p⟩
  simp [origins]

theorem origin_card (F : Finset (Finset Point)) (start : Finset Point → Finset Point) :
    (origins F start).card = ∑ X ∈ F, (start X).card := by
  unfold origins
  rw [card_biUnion]
  · refine sum_congr rfl fun X _ => card_image_of_injective _ ?_
    exact fun _ _ h => congrArg Prod.snd h
  intro X _ Y _ hxy
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨p,_,he⟩ := mem_image.mp ha
  obtain ⟨q,_,he'⟩ := mem_image.mp hb
  exact hxy (congrArg Prod.fst (he.trans he'.symm))

theorem same_track (w : Ranked S G)
    (mono : Monotone fun t => (w.point t).1)
    (tracks : ∀ X, (w.tracks.filter (fun c => w.label c = X)).card ≤ 3)
    {X U : Finset Point} (hx : X ∈ G) (hu : U ⊆ X) (hcard : 4 ≤ U.card)
    (inj : Set.InjOn (fun a : Point => a.1) ↑U) :
    ∃ c i j, c ∈ w.tracks ∧ w.label c = X ∧ i < j ∧ samplesAt w c i ∧ samplesAt w c j ∧
      w.point i ∈ U ∧ w.point j ∈ U ∧ (w.point i).1 < (w.point j).1 := by
  have cov (p : Point) (hp : p ∈ U) := w.covers X hx p (hu hp)
  choose! c hc he t ht hv ha hb using cov
  have hct : (w.tracks.filter (fun j => w.label j = X)).card < U.card :=
    (tracks X).trans_lt hcard
  obtain ⟨p,hp,q,hq,hne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hct
    (f := c) (fun a h => mem_filter.mpr ⟨hc a h,he a h⟩)
  have hpq : p.1 ≠ q.1 := fun e => hne (inj hp hq e)
  have hq' : samplesAt w (c p) (t q) := by
    rw [eq]
    exact ⟨ht q hq,ha q hq,hb q hq⟩
  have hp' : samplesAt w (c p) (t p) := ⟨ht p hp,ha p hp,hb p hp⟩
  rcases hpq.lt_or_gt with h|h
  · have h' : (w.point (t p)).1 < (w.point (t q)).1 := by rwa [hv p hp,hv q hq]
    exact ⟨c p,t p,t q,hc p hp,he p hp,lt_of_not_ge (fun e => h'.not_ge (mono e)),
      hp',hq',by rwa [hv p hp],by rwa [hv q hq],h'⟩
  · have h' : (w.point (t q)).1 < (w.point (t p)).1 := by rwa [hv p hp,hv q hq]
    exact ⟨c p,t q,t p,hc p hp,he p hp,lt_of_not_ge (fun e => h'.not_ge (mono e)),
      hq',hp',by rwa [hv q hq],by rwa [hv p hp],h'⟩

theorem Packets.coverage (h : Packets S F start Q A P) :
    Coverage S F (fun X => (start X).card) A P := by
  intro G hG
  obtain ⟨w,hm,ht⟩ := ordered_paramRanking S G (fun X hx => h.support X (hG hx))
  have picked (e : Finset Point × Point) (he : e ∈ origins G start) := by
    obtain ⟨hx,hp⟩ := origin_mem.mp he
    exact same_track w hm ht hx (h.subset _ (hG hx) _ hp)
      (h.many _ (hG hx) _ hp) (h.separate _ (hG hx) _ hp)
  choose! c i j hc he ho hi hj hl hr hlt using picked
  let a : Family (Finset Point × Point) := ⟨origins G start,i,j,c⟩
  refine ⟨w,a,⟨hc,ho,hi,hj,?_,?_⟩,(origin_card G start).symm.le⟩
  · intro u t
    by_cases hu : u ∈ w.tracks
    · apply le_trans _ (h.load (w.label u) (hG (w.valid u hu)) (w.point t).1)
      apply card_le_card_of_injOn Prod.snd
      · intro e he'
        obtain ⟨ha,hu',hi',hj'⟩ := mem_filter.mp he'
        have eq : w.label u = e.1 := (congrArg w.label hu'.symm).trans (he e ha)
        rw [eq]
        exact mem_filter.mpr ⟨(origin_mem.mp ha).2,_,hl e ha,_,hr e ha,hm hi',hm hj'⟩
      · intro e he' f hf' eq
        obtain ⟨ha,hc',_⟩ := mem_filter.mp he'
        obtain ⟨hb,hc'',_⟩ := mem_filter.mp hf'
        apply Prod.ext _ eq
        exact (he e ha).symm.trans ((congrArg w.label (hc'.trans hc''.symm)).trans (he f hb))
    · have hn : ∀ e ∈ a.arcs, a.track e ≠ u :=
        fun e h' eq => hu (eq ▸ hc e h')
      simp [filter_eq_empty_iff.mpr (show ∀ e ∈ a.arcs,
        ¬(a.track e = u ∧ a.left e ≤ t ∧ t ≤ a.right e) from fun e he' hz => hn e he' hz.1)]
  · intro u v
    by_cases huv : (w.point u).1 < (w.point v).1
    · apply le_trans _ (h.pairs (w.point u) (w.point v) huv)
      apply card_le_card
      intro e he'
      obtain ⟨ha,hu,hv⟩ := mem_filter.mp he'
      obtain ⟨h₁,h₂⟩ := origin_mem.mp ha
      subst u v
      exact mem_filter.mpr ⟨origin_mem.mpr ⟨hG h₁,h₂⟩,hl e ha,hr e ha⟩
    · have hn : ∀ e ∈ a.arcs, ¬(a.left e = u ∧ a.right e = v) := by
        intro e h' he'
        rw [← he'.1,← he'.2] at huv
        exact huv (hlt e h')
      rw [filter_eq_empty_iff.mpr hn,card_empty]
      exact Nat.zero_le _

#print axioms origin_mem
#print axioms origin_card
#print axioms same_track
#print axioms Packets.coverage
end
end OrchardAudit86.GP.Arc
