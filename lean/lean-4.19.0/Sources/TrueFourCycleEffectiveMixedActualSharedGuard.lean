module

public import TrueFourCycleEffectiveMixedActualGuardLoss
public import TrueFourCycleNativeTerminalGuardProbability
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

/-- Both native physical and analytic cavity assumptions can be checked on
the same accepted prefix; neither historical guard is substituted for the other. -/
def effectiveActualMixedSharedGuard (N r : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  nativeC4Strong N i G ∧ degreeGateStrongPrefix N r a i G

theorem effective_mixed_actual_shared_guard_loss {a c : ℝ} (ha : 0<a) (hΓ : a<canonicalBFLGamma)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (q : ℝ) (hq : 0≤q) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := lowerCommonSteps N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun u=> !(actualRankGate T H G (effectiveActualMixedSharedGuard N r a) u))≤
        8*(N:ℝ)^(-q) := by
  obtain ⟨r,hAna⟩ := effective_strong_actual_guard_loss ha hΓ hc hca hcw hcm q hq
  refine ⟨r,?_⟩
  filter_upwards [hAna,eventually_native_c4_strong_bad q hq] with N hAnaN hNatN
  intro T H G
  let A := actualRankGate T H G (nativeC4Strong N)
  let B := actualRankGate T H G (degreeGateStrongPrefix N r a)
  let E := actualRankGate T H G (effectiveActualMixedSharedGuard N r a)
  change prob (actualRankLaw T) (fun u=> !(E u))≤_
  have hP : prob (actualRankLaw T) (fun u=> !(E u)) ≤
      prob (actualRankLaw T) (fun u=> !(A u))+prob (actualRankLaw T) (fun u=> !(B u)) := by
    unfold prob
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg u hu)
    let z := t4ActualPrefixTrace N u
    have hEq : E u=(A u && B u) := by
      change decide (traceGood (effectiveActualMixedSharedGuard N r a) 0 G z)=
        (decide (traceGood (nativeC4Strong N) 0 G z) && decide (traceGood (degreeGateStrongPrefix N r a) 0 G z))
      change decide (traceGood (fun i G=>nativeC4Strong N i G ∧ degreeGateStrongPrefix N r a i G) 0 G z)=_
      rw [traceGood_pair_guard]
      simp
    change bit (!(E u))≤bit (!(A u))+bit (!(B u))
    rw [hEq]
    cases hA : A u <;> cases hB : B u <;> simp [hA,hB,bit]
  exact hP.trans ((add_le_add hNatN hAnaN).trans_eq (by ring))

theorem effective_mixed_prefix_endpoint_shared (N r : ℕ) (a : ℝ)
    (u : ActualRank (physicalCompleteOffers N)) :
    actualRankGate (physicalCompleteOffers N) (lowerCommonSteps N) (physicalCompleteGraph N)
      (effectiveActualMixedSharedGuard N r a) u=true →
    effectiveActualMixedSharedGuard N r a (lowerCommonSteps N) (t4ActualPrefixHost N u) := by
  intro h
  change decide (traceGood (effectiveActualMixedSharedGuard N r a) 0 (physicalCompleteGraph N)
    (t4ActualPrefixTrace N u))=true at h
  exact (by simpa [t4ActualPrefixHost] using native_c4_trace_endpoint _ _ (of_decide_eq_true h))

#print axioms effective_mixed_actual_shared_guard_loss
end
end JSP960.TrueFourCycle

