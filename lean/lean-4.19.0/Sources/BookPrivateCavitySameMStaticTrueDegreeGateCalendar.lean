module

public import BookPrivateCavitySameMStaticTrueDegreeGateDaughterSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

structure DegreeGateClockCalendar (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (A : List DegreeGateWordOffer) (s : ℝ) : Prop where
  nonnegative : ∀ q∈degreeGateDirectRoster T d e p,0≤C q
  distinctPositive : ∀ t∈degreeGateDirectRoster T d e p,∀ q∈degreeGateDirectRoster T d e p,
    q≠t→0<C t→C q≠C t
  disjointZeros : ∀ t∈degreeGateDirectRoster T d e p,∀ q∈degreeGateDirectRoster T d e p,
    q≠t→C t=0→C q=0→ Disjoint (degreeGateOfferWordProfile e t.1 t.2) (degreeGateOfferWordProfile e q.1 q.2)
  sorted : A.Pairwise (fun x y=>C x≤C y)
  nodup : A.Nodup
  active : ∀ q, q∈A ↔ q∈degreeGateDirectRoster T d e p ∧ C q≤s
  time_nonnegative : 0≤s

def degreeGateDirectSurvives (T : Finset Offer) :
    ℕ→Edge→Option Offer→(DegreeGateWordOffer→ℝ)→ℝ→Prop
  | 0,_,_,_,_=>True
  | d+1,e,p,C,s=>∀ t∈degreeGateFirstOffers T e p,
    ¬(C ([],t)=0 ∨ (0<C ([],t) ∧ C ([],t)≤s ∧
      ∀ r∈degreeGateFirstChildren e t,
      degreeGateDirectSurvives T d r (some t) (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t))))

theorem degree_gate_calendar_child (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (A : List DegreeGateWordOffer) (s : ℝ)
    (H : DegreeGateClockCalendar T (d+1) e p C A s) (t : Offer) (r : Edge)
    (ht : t∈degreeGateFirstOffers T e p) (hr : r∈degreeGateFirstChildren e t)
    (hP : 0<C ([],t)) (hS : C ([],t)≤s) :
    DegreeGateClockCalendar T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)])
      (degreeGateDaughterSchedule t r (A.filter fun q=>decide (C q<C ([],t)))) (C ([],t)) := by
  let W : DegreeGateWord := [(t,r)]
  let B := degreeGatePrependCandidate W
  have hRoot : ([],t)∈degreeGateDirectRoster T (d+1) e p :=
    mem_biUnion.mpr ⟨t,ht,mem_insert_self _ _⟩
  have hBr (q : DegreeGateWordOffer) :
      B q∈degreeGateDirectRoster T (d+1) e p ↔ q∈degreeGateDirectRoster T d r (some t) :=
    degree_gate_direct_child_roster T d e p t r ht hr q
  have hInj : Function.Injective B := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hxy
    change ((t,r)::a,b)=((t,r)::c,d) at hxy
    cases hxy
    rfl
  have hBrne (q : DegreeGateWordOffer) : B q≠([],t) := by
    intro he
    have hh := congrArg Prod.fst he
    change (t,r)::q.1=[] at hh
    nomatch hh
  constructor
  · exact fun q hq=>H.nonnegative _ ((hBr q).mpr hq)
  · exact fun x hx y hy hne hp=>H.distinctPositive _ ((hBr x).mpr hx) _ ((hBr y).mpr hy)
      (fun hh=>hne (hInj hh)) hp
  · intro x hx y hy hne hx0 hy0
    have h := H.disjointZeros _ ((hBr x).mpr hx) _ ((hBr y).mpr hy)
      (fun hh=>hne (hInj hh)) hx0 hy0
    change Disjoint (degreeGateOfferWordProfile e (W++x.1) x.2)
      (degreeGateOfferWordProfile e (W++y.1) y.2) at h
    rw [degree_gate_profile_prefix_transport,degree_gate_profile_prefix_transport] at h
    refine disjoint_left.mpr (fun z hzx hzy=>disjoint_left.mp h
      (mem_image.mpr ⟨z,by simpa [W,degreeGateWordEnd] using hzx,rfl⟩)
      (mem_image.mpr ⟨z,by simpa [W,degreeGateWordEnd] using hzy,rfl⟩))
  · exact degree_gate_daughter_order t r _ C (H.sorted.filter _)
  · exact degree_gate_daughter_nodup t r _ (H.nodup.filter _)
  · intro q
    rw [degree_gate_daughter_mem,List.mem_filter,H.active,decide_eq_true_eq,hBr]
    constructor
    · rintro ⟨⟨hq,_⟩,hCut⟩
      exact ⟨hq,hCut.le⟩
    · rintro ⟨hq,hCut⟩
      have hNe := H.distinctPositive _ hRoot _ ((hBr q).mpr hq) (hBrne q) hP
      exact ⟨⟨hq,hCut.trans hS⟩,lt_of_le_of_ne hCut hNe⟩
  · exact hP.le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
