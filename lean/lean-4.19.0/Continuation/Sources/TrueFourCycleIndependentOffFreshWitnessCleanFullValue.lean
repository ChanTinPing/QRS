module

public import TrueFourCycleIndependentOffFreshNativeSignedExponent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exhaustive clean canonical witness → exact signed four-world
value at native depth. The nested cases are genuinely exclusive by
formal cone incomparability; a terminal switch cannot share a
candidate with a descendant arm. -/
theorem off_fresh_clean_full_witness_value
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m)
    (hTM : DegreeGatePositiveSpine C s m.1) (hTN : DegreeGatePositiveSpine C s n.1)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n,
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o) :
    offFreshNativeMixedBit T d e p C s m n=(-1:ℝ)^(offFreshNativeSignedExponent d m n) := by
  induction d generalizing e p C s m n with
  | zero => simp [degreeGateDirectRoster] at hm
  | succ d ih =>
    have hM := off_fresh_roster_first_candidate T d e p m hm
    have hN := off_fresh_roster_first_candidate T d e p n hn
    by_cases hFirst : offFreshFormalHeadOffer m=offFreshFormalHeadOffer n
    · obtain ⟨L,a⟩ := m
      obtain ⟨R,b⟩ := n
      cases L with
      | nil =>
        have hM' : DegreeGateClockCone ([],a) (R,b) := by
          have hB := hN.2
          rw [←hFirst] at hB
          exact degree_gate_root_below_clock_cone e a _ hB
        exact (hmn hM').elim
      | cons x L =>
        obtain ⟨t,l⟩ := x
        cases R with
        | nil =>
          have hN' : DegreeGateClockCone ([],b) ((t,l)::L,a) := by
            have hB := hM.2
            rw [hFirst] at hB
            exact degree_gate_root_below_clock_cone e b _ hB
          exact (hnm hN').elim
        | cons x R =>
          obtain ⟨u,r⟩ := x
          change t=u at hFirst
          subst u
          have ht : t∈degreeGateFirstOffers T e p := hM.1
          have hS := (degree_gate_direct_roster_spec T (d+1) e p ((t,l)::L) a).mp hm
          have hT := (degree_gate_direct_roster_spec T (d+1) e p ((t,r)::R) b).mp hn
          obtain ⟨_,_,hFace,hlE,hlNe,_⟩ := hS.1
          obtain ⟨_,_,_,hrE,hrNe,_⟩ := hT.1
          have hl : l∈degreeGateFirstChildren e t := mem_erase.mpr ⟨hlNe,List.mem_toFinset.mpr hlE⟩
          have hr : r∈degreeGateFirstChildren e t := mem_erase.mpr ⟨hrNe,List.mem_toFinset.mpr hrE⟩
          have hm' := (degree_gate_direct_child_roster T d e p t l ht hl (L,a)).mp hm
          have hn' := (degree_gate_direct_child_roster T d e p t r ht hr (R,b)).mp hn
          change 0<C ([],t) ∧ C ([],t)≤s ∧
            DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) L at hTM
          change 0<C ([],t) ∧ C ([],t)≤s ∧
            DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) R at hTN
          obtain ⟨v,hPair,hNe⟩ := off_fresh_actual_child_has_sibling T e t l hFace hl
          by_cases he : l=r
          · subst r
            have hLow := off_fresh_common_child_full_witness T d e p C s t l ht hl (L,a) (R,b) hW
            have hValue := ih l (some t) (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) (L,a) (R,b)
              hm' hn'
              (fun h=>hmn (degree_gate_prepend_clock_cone [(t,l)] _ _ h))
              (fun h=>hnm (degree_gate_prepend_clock_cone [(t,l)] _ _ h)) hTM.2.2 hTN.2.2 hLow
            have hStep := off_fresh_clean_common_step T d e p C s t l v ht hPair hNe (L,a) (R,b)
              ⟨hTM.1,hTM.2.1⟩ hW
            rw [hValue] at hStep
            simpa [offFreshNativeSignedExponent,pow_succ,mul_neg,mul_one,degreeGatePrependCandidate]
              using hStep
          · have hv : r=v := by
              rw [hPair,mem_insert,mem_singleton] at hr
              exact hr.resolve_left (Ne.symm he)
            subst v
            have hStep := off_fresh_clean_shared_fork_value T d e p C s t l r ht hPair he
              (L,a) (R,b) hm' hn' ⟨hTM.1,hTM.2.1⟩ hTM.2.2 hTN.2.2 hW
            simpa [offFreshNativeSignedExponent,he,degreeGatePrependCandidate] using hStep
    · have hValue := off_fresh_clean_distinct_fork_value T d e p C s
        (offFreshFormalHeadOffer m) (offFreshFormalHeadOffer n)
        hM.1 hN.1 hFirst m n hm hn hM.2 hN.2 hTM hTN hW
      have he : offFreshNativeSignedExponent (d+1) m n=m.1.length+n.1.length+2 := by
        obtain ⟨W,a⟩ := m
        obtain ⟨V,b⟩ := n
        cases W with
        | nil =>
          cases V with
          | nil => rfl
          | cons x V => obtain ⟨u,r⟩ := x; rfl
        | cons x W =>
          obtain ⟨t,l⟩ := x
          cases V with
          | nil => rfl
          | cons y V =>
            obtain ⟨u,r⟩ := y
            change t≠u at hFirst
            simp [offFreshNativeSignedExponent,hFirst]
      rw [he]
      exact hValue

#print axioms off_fresh_clean_full_witness_value
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
