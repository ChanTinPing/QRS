module

public import TrueFourCycleIndependentOffShortActualStoppedSecondMoment
public import TrueFourCycleSameMOrdinaryDebitBandSharp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- The debit of the whole signed score is bounded by the
finite-approximation error and the costs of already grouped scores. -/
theorem off_thin_negative_debit_host_fold {I : Type*} (U : Finset I)
    (actual finite err : ℝ) (score cost : I → ℝ)
    (herr : 0 ≤ err) (hclose : |finite - actual| ≤ err)
    (hsum : finite = ∑ j ∈ U, score j)
    (hcost : ∀ j ∈ U, max 0 (-score j) ≤ cost j) :
    max 0 (-actual) ≤ err + ∑ j ∈ U, cost j := by
  have hnon : 0 ≤ ∑ j ∈ U, cost j :=
    Finset.sum_nonneg fun j hj => (le_max_left 0 (-score j)).trans (hcost j hj)
  apply max_le
  · exact add_nonneg herr hnon
  · have hshift : -actual ≤ err - finite := by
      linarith only [(abs_le.mp hclose).2]
    have htotal : -finite ≤ ∑ j ∈ U, cost j := by
      rw [hsum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j hj =>
        (le_max_right 0 (-score j)).trans (hcost j hj)
    linarith only [hshift, htotal]

/-- All host costs use the same accepted and stopped measure. -/
theorem off_thin_guarded_negative_debit_fold {I : Type*} (U : Finset I)
    (N i : ℕ) (good : ℕ → Graph → Prop)
    (actual finite : Graph → ℝ) (err : ℝ)
    (score cost : I → Graph → ℝ) (bill : I → ℝ)
    (herr : 0 ≤ err)
    (hclose : ∀ G, good i G → |finite G - actual G| ≤ err)
    (hsum : ∀ G, good i G → finite G = ∑ j ∈ U, score j G)
    (hcost : ∀ j ∈ U, ∀ G, good i G → max 0 (-score j G) ≤ cost j G)
    (hbill : ∀ j ∈ U,
      guardedHostMean (physicalCompleteOffers N) good (cost j) i 0
        (physicalCompleteGraph N) ≤ bill j) :
    guardedHostMean (physicalCompleteOffers N) good (fun G => max 0 (-actual G)) i 0
      (physicalCompleteGraph N) ≤ err + ∑ j ∈ U, bill j := by
  let T := physicalCompleteOffers N
  let G₀ := physicalCompleteGraph N
  have hlocal (G : Graph) (hG : good (0 + i) G) :
      max 0 (-actual G) ≤ err + ∑ j ∈ U, cost j G := by
    rw [zero_add] at hG
    exact off_thin_negative_debit_host_fold U (actual G) (finite G) err
      (fun j => score j G) (fun j => cost j G) herr (hclose G hG) (hsum G hG)
      (fun j hj => hcost j hj G hG)
  refine (degree_gate_guarded_mean_mono_terminal T good _ _ i 0 G₀ hlocal).trans ?_
  rw [degree_gate_guarded_mean_add, offShortGuardedFiniteSum U N i good cost]
  exact add_le_add (degree_gate_guarded_mean_const_le T good err herr i 0 G₀)
    (Finset.sum_le_sum hbill)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

/-- The thin estimates can be averaged on the joint guard. Charge
the exact old-only trace mass with the pre-existing crude debit cap. -/
theorem ordinary_native_guarded_debit_le_joint_mean_plus_loss
    (n r i : ℕ) (a : ℝ) (base : Offer) (q₀ C : ℝ) (good : ℕ → Graph → Prop)
    (charge : Graph → ℝ) (hcharge : ∀ G, 0 ≤ charge G)
    (hgood : ∀ G, good i G → ordinaryNativeNegativeDebit n base q₀ i G ≤ charge G)
    (hcrude : ordinaryNativeStepLower n r a base q₀ i C) :
    let T := physicalCompleteOffers n
    let G₀ := physicalCompleteGraph n
    let loss := fun z =>
      actualRankGate T i G₀ (degreeGateStrongPrefix n r a) z &&
        !actualRankGate T i G₀ good z
    ordinaryNativeGuardedDebit n r a base q₀ i ≤
      guardedHostMean T good charge i 0 G₀ + C * prob (actualRankLaw T) loss := by
  classical
  intro T G₀ loss
  let old := degreeGateStrongPrefix n r a
  let Q := prefixLaw T i G₀
  let lost (w : PrefixTrace i) := decide (traceGood old 0 G₀ w) && !decide (traceGood good 0 G₀ w)
  have hRank : prob (actualRankLaw T) loss = prob Q lost :=
    rank_accepted_prefix_probability T i G₀ (completeInitial_nodup n) lost
  change guardedHostMean T old (ordinaryNativeNegativeDebit n base q₀ i) i 0 G₀ ≤ _
  rw [hRank, t4_guarded_mean_eq_prefix_value, prefixValue_eq_mixed_expectation,
    t4_guarded_mean_eq_prefix_value, prefixValue_eq_mixed_expectation]
  let D := ordinaryNativeNegativeDebit n base q₀ i
  have hpoint (w : PrefixTrace i) :
      (if traceGood old 0 G₀ w then D (host G₀ w) else 0) ≤
        (if traceGood good 0 G₀ w then charge (host G₀ w) else 0) + C * bit (lost w) := by
    by_cases ho : traceGood old 0 G₀ w <;> by_cases hg : traceGood good 0 G₀ w
    · have hAt : good i (host G₀ w) := by
        simpa only [Nat.zero_add] using native_c4_trace_endpoint good w hg
      simpa [lost, ho, hg, bit] using hgood (host G₀ w) hAt
    · have hAt : old i (host G₀ w) := by
        simpa only [Nat.zero_add] using native_c4_trace_endpoint old w ho
      have hd : D (host G₀ w) ≤ C := by
        unfold D
        rw [ordinary_native_negative_debit_eq]
        exact max_le hcrude.1 (by linarith only [hcrude.2 (host G₀ w) hAt])
      simpa [lost, ho, hg, bit] using hd
    · simpa [lost, ho, hg, bit] using hcharge (host G₀ w)
    · simp [lost, ho, hg, bit]
  unfold mean prob
  refine (Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (hpoint w)
    (Q.weight_nonneg w hw))).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm _ C]
  rw [← Finset.mul_sum]

end
end JSP960.TrueFourCycle
