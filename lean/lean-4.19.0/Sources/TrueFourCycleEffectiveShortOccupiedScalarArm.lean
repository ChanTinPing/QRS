module

public import TrueFourCycleEffectiveSignedPrefixSpokeNumerics
public import TrueFourCycleEffectiveArmConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section

theorem effective_ordered_scalar_word_abs {k : ℕ} (w : Fin k→ℝ→ℝ)
    (hw : ∀ i,Continuous (w i)) {a b C : ℝ} (hab : a≤b) (hC : 0≤C)
    (hB : ∀ i t,|w i t|≤C) :
    |effectiveArmOrderedConvolution w a b|≤(C*(b-a))^k/(k.factorial:ℝ) := by
  induction k generalizing b with
  | zero => simp [effectiveArmOrderedConvolution]
  | succ k ih =>
    let v := fun t=>effectiveArmOrderedConvolution (fun i : Fin k=>w i.succ) a t
    have hv : Continuous v := effective_arm_convolution_continuous _ (fun i=>hw i.succ) a
    let f := fun t=>w 0 t*v t
    have hf : Continuous f := (hw 0).mul hv
    have hp : Continuous (fun t : ℝ=>C^(k+1)*((t-a)^k/(k.factorial:ℝ))) :=
      continuous_const.mul (((continuous_id.sub continuous_const).pow k).div_const _)
    change |∫ t in a..b,f t|≤_
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    calc
      _ ≤ ∫ t in a..b,C^(k+1)*((t-a)^k/(k.factorial:ℝ)) := by
        apply intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
        intro t ht
        have h := ih (fun i=>w i.succ) (fun i=>hw i.succ) ht.1 (fun i t=>hB i.succ t)
        change |w 0 t*v t|≤_
        rw [abs_mul]
        calc
          _ ≤ C*((C*(t-a))^k/(k.factorial:ℝ)) :=
            mul_le_mul (hB 0 t) h (abs_nonneg _) hC
          _ = _ := by rw [mul_pow,pow_succ]; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_right (f:=fun x : ℝ=>x^k) a,integral_pow,sub_self,
          zero_pow (by omega),sub_zero,mul_pow]
        push_cast [Nat.factorial_succ]
        rw [div_div,mul_div_assoc]

#print axioms effective_ordered_scalar_word_abs
end
end JSP960.TrueFourCycle

