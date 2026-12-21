module

public import TrueFourCycleNativeConnectedIntegratedSource
@[expose] public section

/-! Absorb the pointwise sign of the actual-vs-effective connected
source into the bounded prefix-measurable multiplier. This produces
the integral of the absolute error, not just the absolute integral.
The clock domain and both deterministic horizon functions stay fixed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 6000000 in
theorem eventually_native_connected_absolute_integrated_transfer (W : ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ≤1) :
    ∀ᶠ n : ℕ in atTop,∀
      (root : ∀ T : Offer,Fin 3→{e // e∈faceEdges T})
      (hRoot : ∀ T,Function.Injective (root T))
      (t : Offer→X→Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∀ T,Measurable (t T)) →
      (∀ᵐ x ∂μ,∀ T j,t T x j≤1) →
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ x,|nativeDisabledConnectedAtPrefix n T (root T) (t T x) h-
              nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T x) h| ∂μ))≤
          nativeConnectedTransferBudget W n := by
  classical
  filter_upwards [eventually_native_connected_time_integrated_transfer W μ hμ,
    eventually_native_effective_connected_measurable_time] with n hR hTime
  intro root hRoot t Q ht hBound
  let e (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (x : X) :=
    nativeDisabledConnectedAtPrefix n T (root T) (t T x) h-
      nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T x) h
  let b (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (x : X) :=
    if 0≤e T h x then (1:ℝ) else -1
  have hE (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Measurable (e T h) :=
    ((native_disabled_connected_measurable_time n T (root T) h).comp (ht T)).sub
      ((hTime T (root T) (hRoot T) h).comp (ht T))
  have hB (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Measurable (b T h) :=
    Measurable.ite (measurableSet_le measurable_const (hE T h)) measurable_const measurable_const
  have hBoundB : ∀ᵐ x ∂μ,∀ T∈physicalCompleteOffers n,∀ h∈Q.outcomes,|b T h x|≤1 :=
    Filter.Eventually.of_forall fun x T _ h _ => by
      unfold b
      split <;> norm_num
  have hMul (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
      (fun x=>b T h x * e T h x) = fun x=>|e T h x| := by
    funext x
    unfold b
    split
    next hx => rw [one_mul,abs_of_nonneg hx]
    next hx => rw [neg_one_mul,abs_of_neg (lt_of_not_ge hx)]
  have hIntegral (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
      |∫ x,b T h x*e T h x ∂μ|=∫ x,|e T h x| ∂μ := by
    rw [hMul]
    exact abs_of_nonneg (integral_nonneg fun x=>abs_nonneg (e T h x))
  have hh := hR root hRoot t b 1 (by norm_num) ht hB hBound hBoundB
  change (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
      |∫ x,b T h x*e T h x ∂μ|) ≤ 1*nativeConnectedTransferBudget W n at hh
  simp_rw [hIntegral,one_mul] at hh
  exact hh

end
end JSP960.TrueFourCycle
