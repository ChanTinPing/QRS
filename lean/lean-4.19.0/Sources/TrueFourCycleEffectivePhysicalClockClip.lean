module

public import TrueFourCycleEffectiveArmConvolution
public import TrueFourCycleEffectiveFactorPathWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

def effectivePhysicalClockClip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem effective_physical_clock_clip_mem (t : ℝ) :
    effectivePhysicalClockClip t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem effective_physical_clock_clip_eq {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    effectivePhysicalClockClip t=t := by
  unfold effectivePhysicalClockClip
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem effective_physical_clock_clip_continuous : Continuous effectivePhysicalClockClip :=
  continuous_const.max (continuous_const.min continuous_id)

theorem effective_physical_comp_clamp_continuous {F : Type*} [TopologicalSpace F] (f : ℝ→F)
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    Continuous (fun t=>f (effectivePhysicalClockClip t)) :=
  continuous_iff_continuousOn_univ.mpr (hf.comp effective_physical_clock_clip_continuous.continuousOn
    (fun t _=>effective_physical_clock_clip_mem t))

theorem effective_arm_convolution_congrOn {k : ℕ} (w v : Fin k→ℝ→ℝ)
    {a b : ℝ} (hab : a≤b) (h : ∀ i,EqOn (w i) (v i) (Icc a b)) :
    effectiveArmOrderedConvolution w a b=effectiveArmOrderedConvolution v a b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    dsimp only
    rw [h 0 hz,ih _ _ hz.1 (fun i t ht=>h i.succ ⟨ht.1,ht.2.trans hz.2⟩)]

theorem effective_arm_convolution_with_clamped_weights {k : ℕ} (w : Fin k→ℝ→ℝ)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    effectiveArmOrderedConvolution w a b =
      effectiveArmOrderedConvolution (fun i t=>w i (effectivePhysicalClockClip t)) a b := by
  apply effective_arm_convolution_congrOn _ _ hab
  intro i t ht
  dsimp only
  rw [effective_physical_clock_clip_eq ⟨ha.trans ht.1,ht.2.trans hb⟩]

#print axioms effective_arm_convolution_with_clamped_weights
end
end JSP960.TrueFourCycle
