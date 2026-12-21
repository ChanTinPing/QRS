module

public import TrueFourCycleEffectiveArmMassChart
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

/-- An ordered convolution with the source-nearest mark outermost.
Only its overall signed expansion has the separate (-1)^k. -/
def effectiveArmOrderedConvolution : ∀ {k : ℕ}, (Fin k→ℝ→ℝ)→ℝ→ℝ→ℝ
  | 0,_,_,_ => 1
  | k+1,w,a,b => ∫ z in a..b,w 0 z * effectiveArmOrderedConvolution (fun i : Fin k=>w i.succ) a z

theorem effective_arm_convolution_continuous
    {k : ℕ} (w : Fin k→ℝ→ℝ) (hW : ∀ i,Continuous (w i)) (a : ℝ) :
    Continuous (effectiveArmOrderedConvolution w a) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_primitive (fun u v=>((hW 0).mul (ih _ (fun i=>hW i.succ))).intervalIntegrable u v) a

theorem effective_uniform_arm_eq_ordered_convolution
    {k : ℕ} (w : Fin k→ℝ→ℝ) (hW : ∀ i,Measurable (w i)) (hB : ∀ i t,|w i t|≤1)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    effectiveUniformArmMass w a b = effectiveArmOrderedConvolution w a b := by
  induction k generalizing b with
  | zero => exact effective_uniform_arm_mass_zero w a b
  | succ k ih =>
    rw [effective_uniform_arm_mass_succ w hW hB ha hab hb,effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    dsimp only
    rw [ih (fun i=>w i.succ) (fun i=>hW i.succ) (fun i=>hB i.succ) hz.1 (hz.2.trans hb)]

#print axioms effective_uniform_arm_eq_ordered_convolution
end
end JSP960.TrueFourCycle
