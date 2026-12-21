module

public import TrueFourCycleNativeConnectedTimeMeasurable
public import TrueFourCycleNativeIntegratedTransferBound
public import TrueFourCycleNativeMixedForcingWiring
@[expose] public section

/-! Joint time integral of the actual-to-effective connected error.
The variables integrated over are exogenous; the measurable
multiplier may use the accepted prefix and is uniformly bounded. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeConnectedTransferBudget (W : ℝ) (n : ℕ) : ℝ :=
  2*(22*(n:ℝ)^(3/4:ℝ)+(n:ℝ)^(-13:ℝ)+
    (n:ℝ)^3*((59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W)))

set_option maxHeartbeats 25000000 in
theorem eventually_native_connected_time_integrated_transfer (W : ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ≤1) :
    ∀ᶠ n : ℕ in atTop,∀
      (root : ∀ T : Offer,Fin 3→{e // e∈faceEdges T})
      (hRoot : ∀ T,Function.Injective (root T))
      (t : Offer→X→Fin 3→ℝ)
      (b : Offer→PrefixTrace (lowerCommonSteps n)→X→ℝ) (K : ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      0≤K → (∀ T,Measurable (t T)) → (∀ T h,Measurable (b T h)) →
      (∀ᵐ x ∂μ,∀ T j,t T x j≤1) →
      (∀ᵐ x ∂μ,∀ T∈physicalCompleteOffers n,∀ h∈Q.outcomes,|b T h x|≤K) →
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        |∫ x,b T h x*(nativeDisabledConnectedAtPrefix n T (root T) (t T x) h-
              nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T x) h) ∂μ|)≤
          K*nativeConnectedTransferBudget W n := by
  classical
  filter_upwards [eventually_native_connected_to_effective_source W,
    eventually_native_effective_connected_measurable_time] with n hR hTime
  intro root hRoot t b K Q hK ht hb hBound hB
  let S := physicalCompleteOffers n
  let R := nativeConnectedTransferBudget W n
  let e (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (x : X) :=
    nativeDisabledConnectedAtPrefix n T (root T) (t T x) h-
      nativeEffectiveConnectedAtPrefix n T (root T) (hRoot T) (t T x) h
  let f (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (x : X) := Q.weight h*e T h x
  have hR₀ : 0≤R := by unfold R nativeConnectedTransferBudget; positivity
  have hPoint : ∀ᵐ x ∂μ,(∑ T∈S,∑ h∈Q.outcomes,1*|f T h x|)≤R := by
    filter_upwards [hBound] with x hx
    have hEq : (∑ T∈S,∑ h∈Q.outcomes,1*|f T h x|)=
        (∑ T∈S,∑ h∈Q.outcomes,Q.weight h*|e T h x|) := by
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro h hh
      rw [one_mul]
      change |Q.weight h * e T h x| = _
      rw [abs_mul,abs_of_nonneg (Q.weight_nonneg h hh)]
    rw [hEq]
    exact hR root hRoot (fun T=>t T x) hx
  have hI (T : Offer) (hT : T∈S) (h : PrefixTrace (lowerCommonSteps n)) (hh : h∈Q.outcomes) :
      Integrable (fun x=>b T h x*f T h x) μ := by
    have hM : Measurable (fun x=>b T h x*f T h x) :=
      (hb T h).mul (measurable_const.mul
        (((native_disabled_connected_measurable_time n T (root T) h).comp (ht T)).sub
          ((hTime T (root T) (hRoot T) h).comp (ht T))))
    refine (integrable_const (K*R)).mono' hM.aestronglyMeasurable ?_
    filter_upwards [hPoint,hB] with x hx hk
    have he : |f T h x|≤R := by
      have h₁ : |f T h x|≤∑ u∈Q.outcomes,|f T u x| :=
        Finset.single_le_sum (fun u _=>abs_nonneg (f T u x)) hh
      have h₂ : (∑ u∈Q.outcomes,|f T u x|)≤∑ a∈S,∑ u∈Q.outcomes,|f a u x| :=
        Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun u _=>abs_nonneg (f a u x))) hT
      exact h₁.trans (h₂.trans (by simpa only [one_mul] using hx))
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hk T hT h hh) he (abs_nonneg _) hK
  have hIne := finite_record_weighted_integral_error (μ:=μ) S Q.outcomes (fun _ _=>1) f b
    (fun _ _ _ _=>zero_le_one) hI hB hPoint hK hR₀ hμ
  have hS (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
      (∫ x,b T h x*f T h x ∂μ)=Q.weight h*(∫ x,b T h x*e T h x ∂μ) := by
    calc
      _ = ∫ x,Q.weight h*(b T h x*e T h x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        unfold f
        ring
      _ = _ := integral_const_mul _ _
  have hSumEq :
      (∑ T∈S,∑ h∈Q.outcomes,1*|∫ x,b T h x*f T h x ∂μ|)=
      ∑ T∈S,∑ h∈Q.outcomes,Q.weight h*|∫ x,b T h x*e T h x ∂μ| := by
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro h hh
    rw [one_mul,hS,abs_mul,abs_of_nonneg (Q.weight_nonneg h hh)]
  rw [hSumEq] at hIne
  exact hIne

end
end JSP960.TrueFourCycle
