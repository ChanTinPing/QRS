module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualPathFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateOneSpine (T : Finset Offer) : ℕ→Edge→(DegreeGateWordOffer→ℝ)→ℝ→
    DegreeGateWordOffer→Prop
  | 0,_,_,_,_ => False
  | d+1,e,C,s,([],t) => degreeGateCandidateFailure T d e C s t
  | d+1,e,C,s,((t,r)::W,u) =>
    0<C ([],t) ∧ C ([],t)≤s ∧
      (∀ y∈degreeGateFirstChildren e t, y≠r→degreeGateDirectSurvives T d y (some t)
        (C∘degreeGatePrependCandidate [(t,y)]) (C ([],t))) ∧
      degreeGateOneSpine T d r (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) (W,u)

def degreeGateOneSpineOff (T : Finset Offer) : ℕ→Edge→Option Offer→(DegreeGateWordOffer→ℝ)→ℝ→
    DegreeGateWordOffer→Prop
  | 0,_,_,_,_,_ => False
  | d+1,e,p,C,s,([],t) =>
    ∀ q∈(degreeGateFirstOffers T e p).erase t,degreeGateCandidateFailure T d e C s q
  | d+1,e,p,C,s,((t,r)::W,u) =>
    (∀ q∈(degreeGateFirstOffers T e p).erase t,degreeGateCandidateFailure T d e C s q) ∧
      degreeGateOneSpineOff T d r (some t) (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) (W,u)

theorem degree_gate_one_mark_focus_factor (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (ht : t∈degreeGateFirstOffers T e p)
    (m : DegreeGateWordOffer) (hm : DegreeGateBelowCandidate e t m) (a : Bool) :
    degreeGateDirectSurvives T (d+1) e p (degreeGateOneMarkClock C m a) s ↔
      degreeGateCandidateFailure T d e (degreeGateOneMarkClock C m a) s t ∧
      ∀ q∈(degreeGateFirstOffers T e p).erase t,degreeGateCandidateFailure T d e C s q := by
  let K := degreeGateOneMarkClock C m a
  have hOther (q : Offer) (hq : q∈(degreeGateFirstOffers T e p).erase t) :
      degreeGateCandidateFailure T d e K s q ↔ degreeGateCandidateFailure T d e C s q := by
    apply degree_gate_candidate_failure_congr
    intro z hz
    exact degree_gate_one_mark_clock_inactive C m _ _ (fun h=>
      degree_gate_first_branch_exclusive e q t (mem_erase.mp hq).1 m ⟨h ▸ hz,hm⟩)
  unfold degreeGateDirectSurvives
  change (∀ q∈degreeGateFirstOffers T e p,degreeGateCandidateFailure T d e K s q) ↔ _
  refine ⟨fun H=>⟨H t ht,fun q hq=>(hOther q hq).mp (H q (mem_of_mem_erase hq))⟩,?_⟩
  rintro ⟨hT,hS⟩ q hq
  by_cases he : q=t
  · exact he ▸ hT
  · exact (hOther q (mem_erase.mpr ⟨he,hq⟩)).mpr (hS q (mem_erase.mpr ⟨he,hq⟩))

theorem degree_gate_one_mark_spine (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m : DegreeGateWordOffer)
    (hM : m∈degreeGateDirectRoster T d e p)
    (hChange : ¬(degreeGateDirectSurvives T d e p (degreeGateOneMarkClock C m true) s ↔
      degreeGateDirectSurvives T d e p (degreeGateOneMarkClock C m false) s)) :
    degreeGateOneSpine T d e C s m ∧ degreeGateOneSpineOff T d e p C s m := by
  induction d generalizing e p m C s with
  | zero => simp [degreeGateDirectRoster] at hM
  | succ d ih =>
    rcases m with ⟨W,u⟩
    cases W with
    | nil =>
      have ht := (degree_gate_direct_root_offer T d e p u).mp hM
      have hm : DegreeGateBelowCandidate e u ([],u) := Or.inl rfl
      rw [degree_gate_one_mark_focus_factor T d e p C s u ht _ hm true,
        degree_gate_one_mark_focus_factor T d e p C s u ht _ hm false] at hChange
      have hClock : degreeGateOneMarkClock C ([],u) true ([],u)=0 := by
        simp [degreeGateOneMarkClock,degreeGateTwoMarkClock]
      have hOn : ¬degreeGateCandidateFailure T d e (degreeGateOneMarkClock C ([],u) true) s u := by
        simp [degreeGateCandidateFailure,hClock]
      have hOff : degreeGateOneMarkClock C ([],u) false = C :=
        funext (degree_gate_one_mark_clock_eq_off C _)
      simp only [hOn,false_and,false_iff,not_not,hOff] at hChange
      exact hChange
    | cons tr W =>
      obtain ⟨t,r⟩ := tr
      let m : DegreeGateWordOffer := ((t,r)::W,u)
      have htHr : t∈degreeGateFirstOffers T e p ∧ r∈degreeGateFirstChildren e t := by
        have hSpec := (degree_gate_direct_roster_spec T (d+1) e p _ u).mp hM
        obtain ⟨hT,hp,he,hr,hne,_⟩ := hSpec.1
        exact ⟨mem_filter.mpr ⟨hT,hp,he⟩,mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hr⟩⟩
      obtain ⟨ht,hr⟩ := htHr
      have hmr : (W,u)∈degreeGateDirectRoster T d r (some t) :=
        (degree_gate_direct_child_roster T d e p t r ht hr _).mp hM
      have hm : DegreeGateBelowCandidate e t m := Or.inr ⟨r,hr,List.prefix_append _ _⟩
      change ¬(degreeGateDirectSurvives T (d+1) e p (degreeGateOneMarkClock C m true) s ↔
        degreeGateDirectSurvives T (d+1) e p (degreeGateOneMarkClock C m false) s) at hChange
      rw [degree_gate_one_mark_focus_factor T d e p C s t ht m hm true,
        degree_gate_one_mark_focus_factor T d e p C s t ht m hm false] at hChange
      have hOther : ∀ q∈(degreeGateFirstOffers T e p).erase t,degreeGateCandidateFailure T d e C s q := by
        apply Classical.byContradiction
        intro h
        apply hChange
        exact ⟨fun H=>False.elim (h H.2),fun H=>False.elim (h H.2)⟩
      have hHit : ¬(degreeGateCandidateFailure T d e (degreeGateOneMarkClock C m true) s t ↔
          degreeGateCandidateFailure T d e (degreeGateOneMarkClock C m false) s t) := by
        intro H
        exact hChange (and_congr H Iff.rfl)
      have hClock (a : Bool) : degreeGateOneMarkClock C m a ([],t)=C ([],t) :=
        degree_gate_one_mark_clock_inactive C m _ _ (by simp [m])
      have hTime : 0<C ([],t) ∧ C ([],t)≤s := by
        apply Classical.byContradiction
        intro hn
        apply hHit
        simp [degreeGateCandidateFailure,hClock,hn,←and_assoc]
      simp only [degreeGateCandidateFailure,hClock,hTime.1.ne',false_or,hTime.1,hTime.2,true_and] at hHit
      let C' := C∘degreeGatePrependCandidate [(t,r)]
      have hSide (a : Bool) (y : Edge) (hy : y≠r) :
          degreeGateDirectSurvives T d y (some t)
              (degreeGateOneMarkClock C m a∘degreeGatePrependCandidate [(t,y)]) (C ([],t)) ↔
            degreeGateDirectSurvives T d y (some t) (C∘degreeGatePrependCandidate [(t,y)]) (C ([],t)) := by
        apply degree_gate_direct_survives_congr
        intro v _
        apply degree_gate_one_mark_clock_inactive
        intro he
        apply degree_gate_two_distinct_suffixes t y r hy m.1
        exact ⟨he ▸ List.prefix_append _ _,List.prefix_append _ _⟩
      have hSideLive (y : Edge) (hy : y∈degreeGateFirstChildren e t) (hne : y≠r) :
          degreeGateDirectSurvives T d y (some t) (C∘degreeGatePrependCandidate [(t,y)]) (C ([],t)) := by
        apply Classical.byContradiction
        intro h
        apply hHit
        have H (a : Bool) : ¬(∀ z∈degreeGateFirstChildren e t,
            degreeGateDirectSurvives T d z (some t)
              (degreeGateOneMarkClock C m a∘degreeGatePrependCandidate [(t,z)]) (C ([],t))) :=
            fun H=>h ((hSide a y hne).mp (H y hy))
        exact ⟨fun _=>H false,fun _=>H true⟩
      have hPivot : ¬(degreeGateDirectSurvives T d r (some t) (degreeGateOneMarkClock C' (W,u) true) (C ([],t)) ↔
          degreeGateDirectSurvives T d r (some t) (degreeGateOneMarkClock C' (W,u) false) (C ([],t))) := by
        have hCompose (a : Bool) : degreeGateOneMarkClock C m a∘degreeGatePrependCandidate [(t,r)] =
            degreeGateOneMarkClock C' (W,u) a := by
          funext v
          obtain ⟨V,z⟩ := v
          cases a <;> simp [degreeGateOneMarkClock,degreeGateTwoMarkClock,m,C',
              degreeGatePrependCandidate,Function.comp_def,Prod.mk.injEq]
        intro H
        apply hHit
        apply not_congr
        apply forall₂_congr
        intro y _
        by_cases h : y=r
        · subst y
          rw [hCompose,hCompose]
          exact H
        · exact (hSide true y h).trans (hSide false y h).symm
      obtain ⟨hLower,hLowerOff⟩ := ih r (some t) C' _ _ hmr hPivot
      exact ⟨⟨hTime.1,hTime.2,hSideLive,hLower⟩,hOther,hLowerOff⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
