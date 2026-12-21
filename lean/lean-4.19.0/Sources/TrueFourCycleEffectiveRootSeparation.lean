module

public import TrueFourCycleEffectiveCoreIntegrals
@[expose] public section

/-! Exact root separation when its own tetrahedral face is disabled.
With no such gate the root keeps only its own exogenous lifetime; the
other root observations cannot depend on that lifetime through the
winner. Product factorization then kills the centered moment. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

variable {I : Type*} [DecidableEq I]

theorem orderedCoreWinner_ne_disabled (S : Finset I) (bare : I → Bool)
    (ls : List I) (i : I) (hi : i ∉ S) :
    orderedCoreWinner S bare ls ≠ some i := by
  intro h
  have hs := List.find?_some h
  simp [coreEligible,hi] at hs

theorem orderedCoreWinner_congr_on_enabled (S : Finset I)
    {bare bare' : I → Bool} (h : ∀ i ∈ S, bare i = bare' i) (ls : List I) :
    orderedCoreWinner S bare ls = orderedCoreWinner S bare' ls := by
  unfold orderedCoreWinner
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [coreEligible,hi,h i hi]
  · simp [coreEligible,hi]

def coreRootAnswer (S : Finset I) (bare base fireBeforeHorizon : I → Bool)
    (ls : List I) (i : I) : Bool :=
  base i && !(decide (orderedCoreWinner S bare ls = some i) && fireBeforeHorizon i)

theorem coreRootAnswer_of_disabled (S : Finset I)
    (bare base fire : I → Bool) (ls : List I) (i : I) (h : i ∉ S) :
    coreRootAnswer S bare base fire ls i = base i := by
  simp [coreRootAnswer,orderedCoreWinner_ne_disabled S bare ls i h]

theorem other_core_root_ignores_disabled_root_lifetime
    (S : Finset I) {bare bare' base base' fire : I → Bool}
    (ls : List I) {i j : I} (hi : i ∉ S) (hj : j ≠ i)
    (hBare : ∀ k, k ≠ i → bare k = bare' k)
    (hBase : ∀ k, k ≠ i → base k = base' k) :
    coreRootAnswer S bare base fire ls j = coreRootAnswer S bare' base' fire ls j := by
  have hW := orderedCoreWinner_congr_on_enabled S (fun k hk =>
    hBare k (fun h => hi (h ▸ hk))) ls
  simp only [coreRootAnswer,hW,hBase j hj]

def centeredThirdRawMoment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b c : X → ℝ) : ℝ :=
  (∫ x, a x*b x*c x ∂μ) -
  (∫ x,a x ∂μ)*(∫ x,b x*c x ∂μ) -
  (∫ x,b x ∂μ)*(∫ x,a x*c x ∂μ) -
  (∫ x,c x ∂μ)*(∫ x,a x*b x ∂μ) +
  2*(∫ x,a x ∂μ)*(∫ x,b x ∂μ)*(∫ x,c x ∂μ)

theorem centeredThirdRawMoment_product_separation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X → ℝ) (b c : Y → ℝ) :
    centeredThirdRawMoment (μ.prod ν)
      (a ∘ Prod.fst) (b ∘ Prod.snd) (c ∘ Prod.snd) = 0 := by
  have ha : (∫ z : X × Y, a z.1 ∂μ.prod ν) = ∫ x, a x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) a (fun _ => (1:ℝ))
  have hRight (f : Y → ℝ) : (∫ z : X × Y, f z.2 ∂μ.prod ν) = ∫ y, f y ∂ν := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1:ℝ)) f
  have ht :
      (∫ z : X × Y, a z.1*b z.2*c z.2 ∂μ.prod ν) =
      (∫ x,a x ∂μ)*(∫ y,b y*c y ∂ν) := by
    simpa only [mul_assoc] using integral_prod_mul (μ := μ) (ν := ν) a (fun y => b y*c y)
  unfold centeredThirdRawMoment
  simp only [Function.comp_apply,ha,hRight b,hRight c,hRight (fun y => b y*c y),ht,
    integral_prod_mul (μ := μ) (ν := ν) a b,
    integral_prod_mul (μ := μ) (ν := ν) a c]
  ring

theorem corePairRawCovariance_product_separation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X → ℝ) (b : Y → ℝ) :
    (∫ z : X × Y, a z.1*b z.2 ∂μ.prod ν) -
      (∫ z : X × Y,a z.1 ∂μ.prod ν)*(∫ z : X × Y,b z.2 ∂μ.prod ν) = 0 := by
  have ha : (∫ z : X × Y, a z.1 ∂μ.prod ν) = ∫ x, a x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) a (fun _ => (1:ℝ))
  have hb : (∫ z : X × Y, b z.2 ∂μ.prod ν) = ∫ y, b y ∂ν := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1:ℝ)) b
  rw [integral_prod_mul,ha,hb,sub_self]

end
end JSP960.TrueFourCycle

