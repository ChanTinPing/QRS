module

-- Unverified source: intended for the sole serial Lean checker.
public import TrueFourCycleNativeSourcePhysicalBudget
@[expose] public section

/-! The actual annealed equal/mixed raw-source bounds with the concrete
shared accepted-cut scales substituted. No signed effective-kernel
estimate or private-reference perturbation is used here. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section

theorem eventually_native_raw_sources_physical_actual_rate :
    ∀ᶠ n : ℕ in atTop, ∀ (ρ : Offer→Equiv.Perm (Fin 3)),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let D := lowerCommonD n
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ t, Real.sqrt (1+2*D*t)*|nativeSourceOrderedEqualError n T (ρ T) t h| ∂clockMeasure)) ≤
          1473*(n:ℝ)^(3/4+sharedCutEta:ℝ)
      ∧
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ z,if z.2≤z.1 then effectiveLinkPhysicalProfile D z.1*
              |nativeSourceMixedError n T (ρ T) z.1 z.2 h| else 0
          ∂clockMeasure.prod clockMeasure)) ≤ 491*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_raw_sources_physical_weighted 4,
    eventually_native_raw_physical_budget_cut] with n hWeight hNumeric
  intro ρ
  exact ⟨(hWeight ρ).1.trans hNumeric.2,(hWeight ρ).2.trans hNumeric.1⟩

#print axioms eventually_native_raw_sources_physical_actual_rate
end
end JSP960.TrueFourCycle
