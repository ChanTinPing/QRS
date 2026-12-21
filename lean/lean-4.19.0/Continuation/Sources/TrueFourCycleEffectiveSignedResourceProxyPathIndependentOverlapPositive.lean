module

public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentRight
public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokeMeasured
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- The independent subtraction on a genuinely overlapping pair of
probe prefixes carries an extra inverse D for each shared named
position. This is a count of *reads on the two independent tapes*;
the physical roster still has only L required rim edges. -/
theorem effective_proxy_path_independent_overlap_positive {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (hO : L+1≤k+l)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal ≤
      offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last L))) s*
        ((κ^2)^(k+l)*(U^k/(k.factorial:ℝ))*(V^l/(l.factorial:ℝ)))*
        (D⁻¹)^L*(D⁻¹)^(k+l-L) := by
  intro t s P
  have hφ0 : effectiveLinkPhysicalTime D 0=0 := by simp [effectiveLinkPhysicalTime]
  rw [effective_proxy_left_probe_probability_arm hk t ν,
    effective_proxy_right_probe_probability_arm hl s ν,←hφ0]
  let WL := effectiveSpokeLeftStep hk ν
  let WR := effectiveSpokeRightStep hl ν
  have HL := effective_proxy_uniform_arm_dominated k hD le_rfl hU ht WL
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_left_step_unit hk ν)
    (fun _ y hy=>effective_proxy_life_two_step_majorant _ _
      (hQ _ y ⟨hφ0 ▸ hy.1,hy.2.trans ht⟩) (hQ _ y ⟨hφ0 ▸ hy.1,hy.2.trans ht⟩))
  have HR := effective_proxy_uniform_arm_dominated l hD le_rfl hV hs WR
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_right_step_unit hl ν)
    (fun _ y hy=>effective_proxy_life_two_step_majorant _ _
      (hQ _ y ⟨hφ0 ▸ hy.1,hy.2.trans hs⟩) (hQ _ y ⟨hφ0 ▸ hy.1,hy.2.trans hs⟩))
  let a := offLifetimeTail (ν (.inl 0)) t
  let b := offLifetimeTail (ν (.inl (Fin.last L))) s
  have ha : 0≤a := (effective_lifetime_tail_bounds (ν (.inl 0)) t).1
  have hb : 0≤b := (effective_lifetime_tail_bounds (ν (.inl (Fin.last L))) s).1
  have hF := mul_le_mul (mul_le_mul_of_nonneg_left HL.2 ha)
    (mul_le_mul_of_nonneg_left HR.2 hb) (mul_nonneg hb HR.1)
    (mul_nonneg ha (HL.1.trans HL.2))
  refine hF.trans_eq ?_
  have hFac : (k.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hFal : (l.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hPow : (D⁻¹)^L*(D⁻¹)^(k+l-L)=(D⁻¹)^(k+l) := by
    rw [←pow_add,Nat.add_sub_of_le (show L≤k+l by omega)]
  calc
    _ = a*b*((κ^2)^(k+l)*(U^k/(k.factorial:ℝ))*(V^l/(l.factorial:ℝ)))*
        (D⁻¹)^(k+l) := by
      simp only [sub_zero,pow_add (κ^2),inv_pow,pow_add D]
      field_simp [hD.ne',hFac,hFal]
      ring
    _ = _ := by rw [←hPow];unfold a b;ring

#print axioms effective_proxy_path_independent_overlap_positive
end
end JSP960.TrueFourCycle
