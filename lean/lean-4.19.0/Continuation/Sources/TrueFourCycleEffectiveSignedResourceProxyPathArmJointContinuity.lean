module

public import TrueFourCycleEffectiveArmConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

/-- Both integration endpoints of the heterogeneous ordered arm can
vary continuously. This validates applying two-clock changes after
the literal time cuts have been moved into the integration limits. -/
theorem effective_proxy_arm_joint_continuous
    {k : ℕ} (w : Fin k→ℝ→ℝ) (hW : ∀ i,Continuous (w i)) :
    Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution w z.1 z.2) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    let G := fun (z : ℝ×ℝ) x=>w 0 x*
      effectiveArmOrderedConvolution (fun i : Fin k=>w i.succ) z.1 x
    have hRec := ih (fun i=>w i.succ) (fun i=>hW i.succ)
    have hG : Continuous (Function.uncurry G) := by
      unfold G Function.uncurry
      exact ((hW 0).comp continuous_snd).mul
        (hRec.comp (continuous_fst.fst.prodMk continuous_snd))
    have hB := continuous_parametric_intervalIntegral_of_continuous (μ:=volume)
      (a₀:=0) hG (s:=Prod.snd) continuous_snd
    have hA := continuous_parametric_intervalIntegral_of_continuous (μ:=volume)
      (a₀:=0) hG (s:=Prod.fst) continuous_fst
    have hEq : (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution w z.1 z.2)=
        fun z=>(∫ x in (0:ℝ)..z.2,G z x)-(∫ x in (0:ℝ)..z.1,G z x) := by
      funext z
      have H : Continuous (G z) := hG.comp (continuous_const.prodMk continuous_id)
      have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (H.intervalIntegrable 0 z.1) (H.intervalIntegrable z.1 z.2)
      change (∫ x in z.1..z.2,G z x)=_
      linarith only [hAdd]
    rw [hEq]
    exact hB.sub hA

#print axioms effective_proxy_arm_joint_continuous
end
end JSP960.TrueFourCycle
