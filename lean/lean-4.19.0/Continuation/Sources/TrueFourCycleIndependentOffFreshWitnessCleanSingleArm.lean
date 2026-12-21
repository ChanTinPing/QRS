module

public import TrueFourCycleIndependentOffFreshWitnessSingleChild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- An actual clean single arm is an exact parity, including its
terminal ordinary failure. This induction uses the ambient witness
restriction, never independence between switch worlds. -/
theorem off_fresh_clean_single_arm_value
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p)
    (hTime : DegreeGatePositiveSpine C s m.1)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m m,
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o) :
    offFreshNativeSingleBit T d e p C s m=(-1:ℝ)^(m.1.length+1) := by
  induction d generalizing e p C s m with
  | zero => simp [degreeGateDirectRoster] at hm
  | succ d ih =>
    obtain ⟨W,a⟩ := m
    cases W with
    | nil =>
      have ha := (degree_gate_direct_root_offer T d e p a).mp hm
      have hF := hW ([],a) (by simp [offFreshCompleteConeRoster])
      have hA : degreeGateCandidateFailure T d e C s a := by
        simpa [degreeGateFiniteConeFailure,degreeGateGlobalCandidateFailure,
          degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF
      have hRow : (∏ q∈(degreeGateFirstOffers T e p).erase a,
          degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
        apply Finset.prod_eq_one
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        have hN : ¬DegreeGateClockCone ([],q) ([],a) := by
          rintro (he|⟨r,Z,hZ⟩)
          · exact hne (congrArg Prod.snd he)
          · simp at hZ
        have hF' := off_fresh_full_witness_visited_factor T (d+1) e p C s ([],a) ([],a)
          [] (by trivial) (by simp) (Or.inl rfl) hW q hq hN hN
        have hF'' : degreeGateCandidateFailure T d e C s q := by
          simpa [degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF'
        simp [degreeGateTruth,hF'']
      rw [off_fresh_native_terminal_single T d e p C s a ha]
      simp only [hRow]
      simp [degreeGateTruth,hA]
    | cons x W =>
      obtain ⟨t,l⟩ := x
      let H := [(t,l)]
      let m := (W,a)
      let M := degreeGatePrependCandidate H m
      change M∈degreeGateDirectRoster T (d+1) e p at hm
      change 0<C ([],t) ∧ C ([],t)≤s ∧
        DegreeGatePositiveSpine (C∘degreeGatePrependCandidate H) (C ([],t)) W at hTime
      have hSpec := (degree_gate_direct_roster_spec T (d+1) e p ((t,l)::W) a).mp hm
      obtain ⟨hT,hP,hE,hL,hNe,_⟩ := hSpec.1
      have ht : t∈degreeGateFirstOffers T e p := mem_filter.mpr ⟨hT,hP,hE⟩
      have hl : l∈degreeGateFirstChildren e t := mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hL⟩
      obtain ⟨r,hPair,hDistinct⟩ := off_fresh_actual_child_has_sibling T e t l hE hl
      have hRow : (∏ q∈(degreeGateFirstOffers T e p).erase t,
          degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
        apply Finset.prod_eq_one
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        have hN : ¬DegreeGateClockCone ([],q) M := by
          rintro (he|⟨v,Z,hZ⟩)
          · have hh := congrArg Prod.fst he
            simp [M,H,m,degreeGatePrependCandidate] at hh
          · change (q,v)::Z=(t,l)::W at hZ
            exact hne (congrArg Prod.fst (List.cons.inj hZ).1)
        have hF := off_fresh_full_witness_visited_factor T (d+1) e p C s M M []
          (by trivial) (by simp) (Or.inl (Or.inl rfl)) hW q hq hN hN
        have hF' : degreeGateCandidateFailure T d e C s q := by
          simpa [degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF
        simp [degreeGateTruth,hF']
      have hr : r∈degreeGateFirstChildren e t := by rw [hPair]; simp
      have hAllow : degreeGateAllowedWord T e p [(t,r)] := by
        obtain ⟨hrNe,hrE⟩ := mem_erase.mp hr
        exact ⟨hT,hP,hE,List.mem_toFinset.mp hrE,hrNe,trivial⟩
      have hVis : DegreeGateSpineVisits e M.1 [(t,r)] := Or.inr (Or.inl ⟨r,hr,rfl⟩)
      have hNo : ¬List.IsPrefix [(t,r)] M.1 :=
        fun h=>degree_gate_two_distinct_suffixes t l r hDistinct _ ⟨List.prefix_append _ _,h⟩
      have hRS := off_fresh_full_witness_sibling_survives T (d+1) e p C s M M [(t,r)] hAllow
        (Or.inl hVis) (fun u=>⟨off_fresh_cone_absent_if_not_word_prefix _ _ hNo u,
          off_fresh_cone_absent_if_not_word_prefix _ _ hNo u⟩) hW
      have hR' : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
          (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=1 := by
        have hRS' : degreeGateDirectSurvives T d r (some t)
            (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) := by
          simpa [degreeGateIncoming,degreeGateWordEnd,degreeGateWordLast] using hRS
        simp [degreeGateTruth,hRS']
      have hm' : m∈degreeGateDirectRoster T d l (some t) :=
        (degree_gate_direct_child_roster T d e p t l ht hl m).mp hm
      have hLow := off_fresh_common_child_full_witness T d e p C s t l ht hl m m hW
      have hInd := ih l (some t) (C∘degreeGatePrependCandidate H) (C ([],t)) m hm' hTime.2.2 hLow
      change offFreshNativeSingleBit T (d+1) e p C s M=(-1:ℝ)^(W.length+1+1)
      rw [off_fresh_native_single_arm_relay T d e p C s t l r ht hPair hDistinct m]
      dsimp only [H] at hInd
      simp only [if_pos (And.intro hTime.1 hTime.2.1),hRow,hR',hInd,mul_one,one_mul,pow_succ]
      dsimp only [m]
      ring

#print axioms off_fresh_clean_single_arm_value
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
