module

public import TrueFourCycleEffectiveSignedEventCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

theorem effective_integrable_unit_read {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X→ℝ)
    (hm : Measurable f) (hb : ∀ x,f x∈Icc 0 1) : Integrable f P := by
  apply (integrable_const (μ:=P) (1:ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2

theorem effective_unit_expectation {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X→ℝ)
    (hm : Measurable f) (hb : ∀ x,f x∈Icc 0 1) :
    (∫ x,f x ∂P)∈Icc 0 1 := by
  refine ⟨integral_nonneg (fun x=>(hb x).1),?_⟩
  simpa using integral_mono (effective_integrable_unit_read P f hm hb)
    (integrable_const (μ:=P) (1:ℝ)) (fun x=>(hb x).2)

theorem effective_unit_product_lipschitz {a b c d : ℝ}
    (_ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (hc : c∈Icc 0 1) (_hd : d∈Icc 0 1) :
    |a*b-c*d|≤|a-c|+|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hb.2 (abs_nonneg (a-c)))
    (by simpa using mul_le_mul_of_nonneg_right hc.2 (abs_nonneg (b-d)))

theorem effective_unit_read_l1_le_mismatch {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f g : X→ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x,f x∈Icc 0 1) (bg : ∀ x,g x∈Icc 0 1) :
    (∫ x,|f x-g x| ∂P)≤(P {x | f x≠g x}).toReal := by
  have hEvent : MeasurableSet {x | f x≠g x} := (measurableSet_eq_fun hf hg).compl
  rw [←effective_event_weight_mean P hEvent]
  apply integral_mono (((effective_integrable_unit_read P f hf bf).sub
    (effective_integrable_unit_read P g hg bg)).abs) (effective_event_weight_integrable P hEvent)
  intro x
  by_cases h : f x=g x
  · simp [effectiveProbeEventWeight,h]
  · have h1 := bf x
    have h2 := bg x
    have hx : x∈{y | f y≠g y} := h
    rw [show effectiveProbeEventWeight {y | f y≠g y} x=1 by
      unfold effectiveProbeEventWeight
      exact ite_eq_left hx]
    change |f x-g x|≤1
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem effective_unit_read_mean_l1_bound {X : Type*} [MeasurableSpace X]
    (P : Measure X) (f g : X→ℝ) (hF : Integrable f P) (hG : Integrable g P) :
    |(∫ x,f x ∂P)-(∫ x,g x ∂P)|≤∫ x,|f x-g x|∂P := by
  rw [←integral_sub hF hG]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun x=>f x-g x)

theorem effective_bounded_covariance_mismatch {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (F G F' G' : X→ℝ)
    (hF : Measurable F) (hG : Measurable G) (hF' : Measurable F') (hG' : Measurable G')
    (bF : ∀ x,F x∈Icc 0 1) (bG : ∀ x,G x∈Icc 0 1)
    (bF' : ∀ x,F' x∈Icc 0 1) (bG' : ∀ x,G' x∈Icc 0 1) :
    |((∫ x,F x*G x ∂P)-(∫ x,F x ∂P)*(∫ x,G x ∂P)) -
      ((∫ x,F' x*G' x ∂P)-(∫ x,F' x ∂P)*(∫ x,G' x ∂P))| ≤
      2*((P {x | F x≠F' x}).toReal+(P {x | G x≠G' x}).toReal) := by
  let eF := (P {x | F x≠F' x}).toReal
  let eG := (P {x | G x≠G' x}).toReal
  have fI := effective_integrable_unit_read P F hF bF
  have gI := effective_integrable_unit_read P G hG bG
  have fI' := effective_integrable_unit_read P F' hF' bF'
  have gI' := effective_integrable_unit_read P G' hG' bG'
  have hLF := effective_unit_read_l1_le_mismatch P F F' hF hF' bF bF'
  have hLG := effective_unit_read_l1_le_mismatch P G G' hG hG' bG bG'
  have hFP : Integrable (fun x=>F x*G x) P := effective_integrable_unit_read P _ (hF.mul hG)
    (fun x => ⟨mul_nonneg (bF x).1 (bG x).1,
      (mul_le_of_le_one_left (bG x).1 (bF x).2).trans (bG x).2⟩)
  have hFP' : Integrable (fun x=>F' x*G' x) P := effective_integrable_unit_read P _ (hF'.mul hG')
    (fun x => ⟨mul_nonneg (bF' x).1 (bG' x).1,
      (mul_le_of_le_one_left (bG' x).1 (bF' x).2).trans (bG' x).2⟩)
  have hJ : |(∫ x,F x*G x ∂P)-(∫ x,F' x*G' x ∂P)|≤eF+eG := by
    refine (effective_unit_read_mean_l1_bound P _ _ hFP hFP').trans ?_
    calc
      _ ≤ ∫ x, |F x-F' x|+|G x-G' x|∂P :=
        integral_mono (hFP.sub hFP').abs ((fI.sub fI').abs.add (gI.sub gI').abs)
          (fun x=>effective_unit_product_lipschitz (bF x) (bG x) (bF' x) (bG' x))
      _ ≤ _ := by
        have hs := integral_add (fI.sub fI').abs (gI.sub gI').abs
        change (∫ x,|F x-F' x|+|G x-G' x|∂P)=
          (∫ x,|F x-F' x|∂P)+(∫ x,|G x-G' x|∂P) at hs
        rw [hs]
        exact add_le_add hLF hLG
  have hP : |(∫ x,F x ∂P)*(∫ x,G x ∂P)-(∫ x,F' x ∂P)*(∫ x,G' x ∂P)|≤eF+eG := by
    refine (effective_unit_product_lipschitz (effective_unit_expectation P F hF bF)
      (effective_unit_expectation P G hG bG)
      (effective_unit_expectation P F' hF' bF')
      (effective_unit_expectation P G' hG' bG')).trans ?_
    exact add_le_add ((effective_unit_read_mean_l1_bound P F F' fI fI').trans hLF)
      ((effective_unit_read_mean_l1_bound P G G' gI gI').trans hLG)
  set a := ∫ x,F x*G x ∂P
  set b := (∫ x,F x ∂P)*(∫ x,G x ∂P)
  set c := ∫ x,F' x*G' x ∂P
  set d := (∫ x,F' x ∂P)*(∫ x,G' x ∂P)
  change |(a-b)-(c-d)|≤2*(eF+eG)
  rw [show (a-b)-(c-d)=(a-c)-(b-d) by ring]
  have hh := (abs_sub (a-c) (b-d)).trans (add_le_add hJ hP)
  linarith

#print axioms effective_bounded_covariance_mismatch
end
end JSP960.TrueFourCycle
