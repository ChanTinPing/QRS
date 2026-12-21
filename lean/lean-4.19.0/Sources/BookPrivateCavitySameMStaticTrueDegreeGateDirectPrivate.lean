module

public import BookPrivateCavitySameMStaticTrueDegreeGateCalendar
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_direct_root_offer (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (t : Offer) :
    ([],t)∈degreeGateDirectRoster T (d+1) e p ↔ t∈degreeGateFirstOffers T e p := by
  rw [degree_gate_direct_roster_spec]
  simp [DegreeGatePrivateWordOfferOK,degreeGateFirstOffers,degreeGateWordEnd,degreeGateWordLast,
    degreeGateAllowedWord]

/-- On deterministic generic clocks, with simultaneous disjoint atoms,
the actual chronological scan on the finite logical cover is the
finite-depth private recursion, including exact daughter cutoffs. -/
theorem degree_gate_calendar_chronological_eq_private (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (A : List DegreeGateWordOffer) (s : ℝ)
    (H : DegreeGateClockCalendar T d e p C A s) :
    []∈degreeGateWordScan e A (degreeGateDirectResources T d e p) ↔
      degreeGateDirectSurvives T d e p C s := by
  induction d generalizing e p C A s with
  | zero =>
    have hA : A=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have Ht := (H.active t).mp ht
      simp [degreeGateDirectRoster] at Ht
    simp [hA,degreeGateDirectResources,degreeGateWordScan,degreeGateDirectSurvives]
  | succ d ih =>
    let G := degreeGateDirectResources T (d+1) e p
    have hG : []∈G := mem_insert_self _ _
    have hLive (q : DegreeGateWordOffer) (hq : q∈A) : degreeGateOfferWordProfile e q.1 q.2⊆G :=
      degree_gate_direct_profile_live T (d+1) e p q ((H.active q).mp hq).1
    rw [degree_gate_logical_clock_relative e A C G hG hLive H.nodup H.sorted
      (fun q hq=>H.nonnegative q ((H.active q).mp hq).1)
      (fun t ht q hq=>H.distinctPositive t ((H.active t).mp ht).1 q ((H.active q).mp hq).1)
      (fun t ht q hq=>H.disjointZeros t ((H.active t).mp ht).1 q ((H.active q).mp hq).1)]
    have hLocal (t : Offer) (ht : t∈degreeGateFirstOffers T e p)
        (hp : 0<C ([],t)) (hc : C ([],t)≤s) :
        (∀ r∈degreeGateFirstChildren e t,degreeGateWordChild e t r
          (A.filter fun q=>decide (C q<C ([],t))) G) ↔
        (∀ r∈degreeGateFirstChildren e t,degreeGateDirectSurvives T d r (some t)
          (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t))) := by
      apply forall₂_congr
      intro r hr
      rw [degree_gate_logical_daughter_survival T d e p t r ht hr]
      exact ih r (some t) _ _ _ (degree_gate_calendar_child T d e p C A s H t r ht hr hp hc)
    unfold degreeGateDirectSurvives
    constructor
    · intro Hscan t ht hh
      have hT := (degree_gate_direct_root_offer T d e p t).mpr ht
      rcases hh with hz|⟨hp,hc,hh⟩
      · have hA := (H.active ([],t)).mpr ⟨hT,hz ▸ H.time_nonnegative⟩
        exact Hscan t hA (Or.inl hz)
      · have hA := (H.active ([],t)).mpr ⟨hT,hc⟩
        exact Hscan t hA (Or.inr ((hLocal t ht hp hc).mpr hh))
    · intro Hpriv t ht hh
      obtain ⟨hT,hc⟩ := (H.active ([],t)).mp ht
      have ht' := (degree_gate_direct_root_offer T d e p t).mp hT
      rcases hh with hz|hChildren
      · exact Hpriv t ht' (Or.inl hz)
      · by_cases hz : C ([],t)=0
        · exact Hpriv t ht' (Or.inl hz)
        · have hp : 0<C ([],t) := lt_of_le_of_ne (H.nonnegative _ hT) (Ne.symm hz)
          exact Hpriv t ht' (Or.inr ⟨hp,hc,(hLocal t ht' hp hc).mp hChildren⟩)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
