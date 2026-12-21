module

public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseCovarianceDominance
public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Classical
noncomputable section

/-- The homogeneous positive comparison law. It exists on one
genuine lifetime coordinate even when the physical ceiling is 1.
The finite native process is not changed to this law. -/
def effectiveProxyHomogeneousLife (D : ℝ) : Measure ℝ :=
  Measure.map (fun z : ℝ=>(1/z^2-1)/(2*D)) (volume.restrict (Ioc (0:ℝ) 1))

instance effectiveProxyHomogeneousLife_isProbability (D : ℝ) :
    IsProbabilityMeasure (effectiveProxyHomogeneousLife D) := by
  letI : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  unfold effectiveProxyHomogeneousLife
  apply isProbabilityMeasure_map
  exact (show Measurable (fun z : ℝ=>(1/z^2-1)/(2*D)) by fun_prop).aemeasurable

private theorem effective_proxy_homogeneous_quantile {D t z : ℝ}
    (hD : 0<D) (ht : 0≤t) (hz : 0<z) :
    t<(1/z^2-1)/(2*D) ↔ z<1/Real.sqrt (1+2*D*t) := by
  let R := Real.sqrt (1+2*D*t)
  have hR : 0<R := Real.sqrt_pos.mpr (by positivity)
  have hS : R^2=1+2*D*t := Real.sq_sqrt (by positivity)
  rw [lt_div_iff₀ (show 0<2*D by positivity),lt_sub_iff_add_lt,
    lt_div_iff₀ (show 0<z^2 by positivity)]
  change (t*(2*D)+1)*z^2<1 ↔ z<1/R
  rw [lt_div_iff₀ hR,←sq_lt_sq₀ (show 0≤z*R by positivity) (by norm_num : (0:ℝ)≤1),
    mul_pow,hS,one_pow]
  constructor <;> intro h <;> convert h using 1 <;> ring

theorem effective_proxy_homogeneous_life_tail_nonneg {D t : ℝ} (hD : 0<D) (ht : 0≤t) :
    offLifetimeTail (effectiveProxyHomogeneousLife D) t=effectiveProxySafeProfile D t := by
  unfold effectiveProxyHomogeneousLife offLifetimeTail
  rw [Measure.map_apply (show Measurable (fun z : ℝ=>(1/z^2-1)/(2*D)) by fun_prop)
    measurableSet_Ioi,Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
  let r := 1/Real.sqrt (1+2*D*t)
  have hR : 0<r := by unfold r; positivity
  have h₁ : 1≤Real.sqrt (1+2*D*t) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity : 0 ≤ 2*D*t) : (1:ℝ) ≤ 1+2*D*t)
  have hr : r≤1 := by
    unfold r
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hSet : (fun z : ℝ=>(1/z^2-1)/(2*D)) ⁻¹' Ioi t∩Ioc (0:ℝ) 1=Ioo 0 r := by
    ext z
    constructor
    · rintro ⟨hz,hZ⟩
      exact ⟨hZ.1,(effective_proxy_homogeneous_quantile hD ht hZ.1).1 hz⟩
    · intro hz
      exact ⟨(effective_proxy_homogeneous_quantile hD ht hz.1).2 hz.2,
        hz.1,hz.2.le.trans hr⟩
  rw [hSet,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hR.le]
  simp only [r,effectiveProxySafeProfile,max_eq_right ht,effectiveLinkPhysicalProfile]

theorem effective_proxy_homogeneous_life_tail {D : ℝ} (hD : 0<D) (t : ℝ) :
    offLifetimeTail (effectiveProxyHomogeneousLife D) t=effectiveProxySafeProfile D t := by
  by_cases ht : 0≤t
  · exact effective_proxy_homogeneous_life_tail_nonneg hD ht
  · have hs : (fun z : ℝ=>(1/z^2-1)/(2*D)) ⁻¹' Ioi t∩Ioc (0:ℝ) 1=Ioc 0 1 := by
      ext z
      constructor
      · exact fun hz=>hz.2
      · intro hz
        have hz' : z∈Ioc (0:ℝ) 1 := hz
        have hpos : 0≤(1/z^2-1)/(2*D) := by
          have hz2 : 0<z^2 := pow_pos hz'.1 _
          have hzz : z^2≤1 := pow_le_one₀ hz'.1.le hz'.2
          exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hz2).2 (by linarith))) (by positivity)
        exact ⟨(lt_of_not_ge ht).trans_le hpos,hz⟩
    unfold effectiveProxyHomogeneousLife offLifetimeTail
    rw [Measure.map_apply (show Measurable (fun z : ℝ=>(1/z^2-1)/(2*D)) by fun_prop)
      measurableSet_Ioi,Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop)),hs,
      Real.volume_Ioc]
    simp [effectiveProxySafeProfile,max_eq_left (le_of_not_ge ht),effectiveLinkPhysicalProfile]

#print axioms effective_proxy_homogeneous_life_tail
end
end JSP960.TrueFourCycle
