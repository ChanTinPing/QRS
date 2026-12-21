module

public import TrueFourCyclePrefixSignedGradientPower
public import TerminalDegreeLateEnergyThinSameMPrefixDensity
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

def nativeC4LeftGradient (n : ℕ) (r : OriginalRank n) (base : Offer) (u v : Fin n) : ℝ :=
  signedGradient (signedCenter (nativePrefixGradientField n
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)) base)
    (nativeC4PrefixPredictedDensity n r)) u v

set_option maxHeartbeats 1700000 in
theorem native_C4_prefix_gradient_rank_power :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
        (∃ (base : Offer) (u v : Fin n), C*√(n:ℝ)*nativePrefixCenterRadius n <
          |nativeC4LeftGradient n r base u v|)) ≤
        7*(n:ℝ)^(-1:ℝ)+8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := by
  obtain ⟨C,hC,hPower⟩ := native_gradient_guard_power
  have hA : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAγ : nativeGradientA<canonicalBFLGamma := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  let c := nativeGradientA/12
  have hc : 0<c := by unfold c; positivity
  have h6 : 6*c≤nativeGradientA := by unfold c; linarith
  have h6ε : 6*c≤2*sharedCutEta := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have h6m : 6*c≤1/2 := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨k,hK⟩ := degree_gate_strong_prefix_base_loss hc h6 h6ε h6m 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hPower,hK,t4_eventually_cut_gate hA hAγ 1 (by norm_num),
    native_prefix_center_polynomial_any_cut] with n hPower hK hBase hCenter
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let P := actualRankLaw T
  let A := actualRankGate T H g (t4ActualGood n nativeGradientA)
  let B := actualRankGate T H g (degreeGateStrongPrefix n k nativeGradientA)
  let D := fun r : OriginalRank n => decide (4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))≤
    |nativePrefixCenterAt n H r-nativeDegreeScale n/(n:ℝ)|)
  let F := fun r : OriginalRank n=>decide (∃ (base : Offer) (u v : Fin n), C*√(n:ℝ)*nativePrefixCenterRadius n <
          |nativeC4LeftGradient n r base u v|)
  change prob P F≤_
  have hBase' : prob P (fun r=>!A r)≤5*(n:ℝ)^(-1:ℝ) := hBase
  have hK' : prob P (fun r=>A r && !B r)≤2*(n:ℝ)^(-1:ℝ) := hK
  have hStrong : prob P (fun r=> !B r)≤7*(n:ℝ)^(-1:ℝ) := by
    have hm := prob_mono_on P (fun r=> !B r) (fun r=> (!A r) || (A r && !B r)) (by
      intro r _ h
      cases hA : A r <;> simp_all only [Bool.not_false,Bool.false_or,Bool.true_or,
        Bool.true_and,Bool.not_true])
    refine hm.trans ((finite_prob_or_bound P (fun r=>!A r) (fun r=>A r && !B r)).trans ?_)
    linarith only [hBase',hK']
  have hM := prob_mono_on P F (fun r=> (!B r) || D r) (by
    intro r hr hF
    by_cases hB : B r=true
    · by_cases hD : D r=true
      · simp [hD]
      · exfalso
        obtain ⟨base,u,v,hV⟩ := of_decide_eq_true hF
        have hGoodTrace : traceGood (degreeGateStrongPrefix n k nativeGradientA) 0 g
            (nativeC4OriginalPrefix n r) := of_decide_eq_true hB
        have hGood := traceGood_final_guard _ 0 g _ hGoodTrace
        rw [Nat.zero_add] at hGood
        have hD' : |nativeC4PrefixPredictedDensity n r-nativeDegreeScale n/(n:ℝ)| ≤
            4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) := by
          apply le_of_not_gt
          intro hD''
          exact hD (decide_eq_true hD''.le)
        exact (not_lt_of_ge (hPower k H _ hGood _ hD' base u v)) hV
    · cases h : B r <;> simp_all)
  refine hM.trans ((finite_prob_or_bound P (fun r=>!B r) D).trans ?_)
  have hD' : prob P D≤8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := hCenter H
  linarith only [hStrong,hD']

#print axioms native_C4_prefix_gradient_rank_power
end
end JSP960.TrueFourCycle
