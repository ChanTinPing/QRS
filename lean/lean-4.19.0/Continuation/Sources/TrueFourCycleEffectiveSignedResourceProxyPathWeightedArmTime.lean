module

public import TrueFourCycleEffectiveOrderedPhaseVolume
public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

/-- One physical path arm with all ordinary two-life weights. Exact
heterogeneous majorization can use this homogeneous ordered integral;
each ordinary named face costs one D⁻¹, with the factorial preserved
in the true phase difference, not replaced by an interval supremum. -/
theorem effective_proxy_ordered_arm_Q_squared
    (k : ℕ) {D a b : ℝ} (hD : 0<D) (ha : 0≤a) (hab : a≤b)
    (hb : effectiveLinkPhysicalTime D b≤1) :
    effectiveOrderedArmMass (fun _ : Fin k=>clockMeasure)
      (fun _ t=>effectiveProxySafeProfile D t^2)
      (effectiveLinkPhysicalTime D a) (effectiveLinkPhysicalTime D b) =
        (b-a)^k/((k.factorial:ℝ)*D^k) := by
  let φ := effectiveLinkPhysicalTime D
  let Q := effectiveProxySafeProfile D
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hφ : StrictMono φ := by
    intro x y hxy
    unfold φ effectiveLinkPhysicalTime
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1)
      (by positivity)
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have hA : 0≤φ a := hφ0 ▸ hφ.monotone ha
  have hC := effective_proxy_safe_profile_cont hD
  have hBound (t : ℝ) : |Q t^2|≤1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ max (0:ℝ) t := le_max_left _ _
    have hS : 1≤Real.sqrt (1+2*D*max 0 t) :=
      by simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt
        (show (1:ℝ)≤1+2*D*max 0 t from le_add_of_nonneg_right (by positivity)))
    have hq : Q t≤1 := by
      unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile
      exact (div_le_iff₀ (by positivity)).mpr (by simpa using hS)
    have hp : 0≤Q t := by unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile; positivity
    exact (pow_le_pow_left₀ hp hq 2).trans_eq (by norm_num)
  induction k generalizing b with
  | zero =>
    simp [effectiveOrderedArmMass,EffectiveOrderedMarkWindow,EffectiveOrderedMarkPrefix,Measure.real]
  | succ k ih =>
    rw [effective_finite_ordered_arm_mass_succ (k := k) (fun _ => clockMeasure)
      (fun _ t => effectiveProxySafeProfile D t ^ 2) (fun _ => (hC.pow 2).measurable)
      (fun _ => hBound)]
    let A := fun z=>effectiveOrderedArmMass (fun _ : Fin k=>clockMeasure)
      (fun _ t=>Q t^2) (φ a) z
    have E : (fun z=>if φ a<z ∧ z<φ b then Q z^2*A z else 0) =
      (Ioo (φ a) (φ b)).indicator (fun z=>Q z^2*A z) := by
      ext z
      simp [Set.indicator,Set.mem_Ioo]
    change (∫ z, (if φ a<z ∧ z<φ b then Q z^2*A z else 0) ∂clockMeasure)=_
    rw [E,MeasureTheory.integral_indicator measurableSet_Ioo]
    unfold clockMeasure
    rw [Measure.restrict_restrict_of_subset (show Ioo (φ a) (φ b)⊆Ioc (0:ℝ) 1 from
      fun _ hz=>⟨lt_of_le_of_lt hA hz.1,hz.2.le.trans hb⟩)]
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (hφ.monotone hab)]
    let u := fun t=>Real.log (1+2*D*max 0 t)/2
    have hU (t : ℝ) (ht : t∈Icc (φ a) (φ b)) : φ (u t)=t := by
      have ht0 := hA.trans ht.1
      have hLog : 0 < 1 + 2*D*t := by positivity
      unfold φ effectiveLinkPhysicalTime u
      rw [max_eq_right ht0, show 2*(Real.log (1+2*D*t)/2) = Real.log (1+2*D*t) by ring,
        Real.exp_log hLog]
      field_simp [hD.ne']
      ring
    have huC : Continuous u := by
      unfold u
      have hP : Continuous (fun t : ℝ=>1+2*D*max 0 t) := by fun_prop
      refine (hP.log (fun t=>?_)).div_const (2:ℝ)
      have H : 0 ≤ max (0:ℝ) t := le_max_left _ _
      positivity
    let f := fun t=>Q t^2*((u t-a)^k/((k.factorial:ℝ)*D^k))
    have hf : Continuous f :=
      (hC.pow 2).mul (((huC.sub continuous_const).pow _).div_const _)
    have hI : (∫ z in φ a..φ b,Q z^2*A z)=∫ z in φ a..φ b,f z := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (hφ.monotone hab)] at ht
      have hEq := hU t ht
      have hau : a≤u t := hφ.le_iff_le.mp (ht.1.trans_eq hEq.symm)
      have hUb : φ (u t)≤1 := hEq.le.trans (ht.2.trans hb)
      have H := ih hau hUb
      change effectiveLinkPhysicalTime D (u t)=t at hEq
      rw [hEq] at H
      change A t=(u t-a)^k/((k.factorial:ℝ)*D^k) at H
      exact congrArg (fun v=>Q t^2*v) H
    rw [hI]
    have hJ := intervalIntegral.integral_comp_mul_deriv
      (f:=φ) (f':=fun v=>Real.exp (2*v)/D) (a:=a) (b:=b) (g:=f)
      (fun v _=>effective_link_physical_time_deriv D v hD) (by fun_prop) hf
    rw [←hJ]
    have hI' : (∫ x in a..b,(f ∘ φ) x*(Real.exp (2*x)/D)) =
        ∫ x in a..b,(x-a)^k/((k.factorial:ℝ)*D^(k+1)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hX := hφ.monotone hx.1
      have hY := hφ.monotone hx.2
      have hE := hU (φ x) ⟨hX,hY⟩
      have heq : u (φ x)=x := hφ.injective hE
      have hQ := effective_proxy_safe_profile_phase hD (ha.trans hx.1)
      have hExp := effective_proxy_phase_square x
      change Q (φ x)^2*((u (φ x)-a)^k/((k.factorial:ℝ)*D^k))*(Real.exp (2*x)/D)=(x-a)^k/((k.factorial:ℝ)*D^(k+1))
      rw [heq,show Q (φ x)=Real.exp (-x) from hQ,pow_succ]
      have hn : (k.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero k)
      calc
        _ = ((x-a)^k/((k.factorial:ℝ)*(D^k*D)))*(Real.exp (2*x)*Real.exp (-x)^2) := by
          field_simp [hD.ne',hn]
        _ = _ := by rw [hExp,mul_one,pow_succ]
    rw [hI',intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_right
      (f:=fun x : ℝ=>x^k) a,integral_pow,sub_self,zero_pow (by omega),sub_zero]
    push_cast [Nat.factorial_succ]
    rw [div_div]
    congr 1
    ring

#print axioms effective_proxy_ordered_arm_Q_squared

end
end JSP960.TrueFourCycle

