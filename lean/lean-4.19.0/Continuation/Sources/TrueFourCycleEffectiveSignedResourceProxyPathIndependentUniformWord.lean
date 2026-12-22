module

public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentOverlapPositive
public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatCentralScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- The entire overlap bill has one additional inverse density per
word. Integrate the independent clock banks before summing lengths:
both Taylor series cancel the two actual phase endpoint factors. -/
theorem effective_proxy_independent_uniform_word {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 1≤D) (hU : 0≤U) (hV : 0≤V)
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    effectiveProxyIndepOverlapBill (fun _=>clockMeasure) ν
      (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V) ≤ 4*(D⁻¹)^(L+1) := by
  classical
  let t := effectiveLinkPhysicalTime D U
  let s := effectiveLinkPhysicalTime D V
  let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
  let A := offLifetimeTail (ν (.inl 0)) t
  let B := offLifetimeTail (ν (.inl (Fin.last L))) s
  have hD₀ : 0<D := by linarith
  have hAB : A*B≤κ^2*Real.exp (-(U+V)) := by
    have HA := hQ (.inl 0) t ht
    have HB := hQ (.inl (Fin.last L)) s hs
    rw [effective_proxy_safe_profile_phase hD₀ hU] at HA
    rw [effective_proxy_safe_profile_phase hD₀ hV] at HB
    refine (mul_le_mul HA HB ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
    rw [show -(U+V)=-U + -V by ring,Real.exp_add]
    ring
  have hT (k l : Fin (L+1)) :
      (if L+1≤k.val+l.val then
       (P (EffectiveLeftProbeEvent k.val t)).toReal*
        (P (EffectiveRightProbeEvent l.val s)).toReal else 0)≤
      (4*Real.exp (-(U+V))*(D⁻¹)^(L+1))*effectiveFactorialLengthWeight U V (k.val,l.val) := by
    have hg : 0≤effectiveFactorialLengthWeight U V (k.val,l.val) := by
      unfold effectiveFactorialLengthWeight
      positivity
    by_cases h : L+1≤k.val+l.val
    · rw [ite_eq_left h]
      have hk : k.val≤L := Nat.le_of_lt_succ k.isLt
      have hl : l.val≤L := Nat.le_of_lt_succ l.isLt
      have H := effective_proxy_path_independent_overlap_positive hk hl h ν
        hD₀ hU hV ht.2 hs.2 hQ
      change _≤A*B*((κ^2)^(k.val+l.val)*(U^k.val/(k.val.factorial:ℝ))*
        (V^l.val/(l.val.factorial:ℝ)))*(D⁻¹)^L*(D⁻¹)^(k.val+l.val-L) at H
      refine H.trans ?_
      have hK : κ^2*(κ^2)^(k.val+l.val)≤4 := by
        have HH : κ^(2+2*(k.val+l.val):ℕ)≤κ^((2*L+1)+(2*L+1):ℕ) :=
          pow_le_pow_right₀ hκ (by omega)
        rw [pow_add,pow_mul] at HH
        rw [show (2*L+1)+(2*L+1)=(2*L+1)*2 by omega,pow_mul] at HH
        exact HH.trans ((pow_le_pow_left₀ (by positivity) hκL 2).trans_eq (by norm_num))
      have hI : (D⁻¹)^(k.val+l.val-L)≤D⁻¹ := by
        have H := pow_le_pow_of_le_one (inv_nonneg.mpr hD₀.le)
          (inv_le_one_of_one_le₀ hD) (show 1≤k.val+l.val-L by omega)
        simpa using H
      calc
        _ ≤ (κ^2*Real.exp (-(U+V)))*((κ^2)^(k.val+l.val)*(U^k.val/(k.val.factorial:ℝ))*
          (V^l.val/(l.val.factorial:ℝ)))*(D⁻¹)^L*D⁻¹ := by gcongr
        _ = (κ^2*(κ^2)^(k.val+l.val))*(Real.exp (-(U+V))*(D⁻¹)^(L+1)*
          effectiveFactorialLengthWeight U V (k.val,l.val)) := by
          unfold effectiveFactorialLengthWeight
          rw [pow_succ]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)
    · rw [ite_eq_right h]; positivity
  have hSum :
      (∑ k : Fin (L+1),∑ l : Fin (L+1),effectiveFactorialLengthWeight U V (k.val,l.val))≤
        Real.exp (U+V) := by
    simpa only [←Fin.sum_univ_eq_sum_range] using
      effective_proxy_repeat_factorial_sum (range (L+1)) (range (L+1)) hU hV
  unfold effectiveProxyIndepOverlapBill
  calc
    _ ≤ ∑ k : Fin (L+1),∑ l : Fin (L+1),
        (4*Real.exp (-(U+V))*(D⁻¹)^(L+1))*effectiveFactorialLengthWeight U V (k.val,l.val) :=
      sum_le_sum fun k _=>sum_le_sum fun l _=>hT k l
    _ ≤ (4*Real.exp (-(U+V))*(D⁻¹)^(L+1))*Real.exp (U+V) := by
      simp only [←mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = 4*(D⁻¹)^(L+1) := by
      have hExp : Real.exp (-(U+V))*Real.exp (U+V)=1 := by
        rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
      calc
        _ = (4*(D⁻¹)^(L+1))*(Real.exp (-(U+V))*Real.exp (U+V)) := by ring
        _ = _ := by rw [hExp,mul_one]

#print axioms effective_proxy_independent_uniform_word
end
end JSP960.TrueFourCycle
