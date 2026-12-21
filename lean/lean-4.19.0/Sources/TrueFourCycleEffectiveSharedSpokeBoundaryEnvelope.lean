module

public import TrueFourCycleEffectiveSharedSpokeBoundaryReflected
public import TrueFourCycleEffectiveSharedSpokeJacobian
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_spoke_cov_nonnegative_le_either (m : Measure ℝ) [IsProbabilityMeasure m]
    (a b : ℝ) :
    0≤effectivePathSpokeCov m a b ∧
    effectivePathSpokeCov m a b≤offLifetimeTail m a ∧
    effectivePathSpokeCov m a b≤offLifetimeTail m b := by
  have hlo := effective_lifetime_tail_bounds m (min a b)
  have hhi := effective_lifetime_tail_bounds m (max a b)
  have hDom : effectivePathSpokeCov m a b≤offLifetimeTail m (max a b) := by
    unfold effectivePathSpokeCov
    apply mul_le_of_le_one_right hhi.1
    linarith [hlo.1]
  have hMono : Antitone (offLifetimeTail m) := by
    intro x y hxy
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hxy))
  exact ⟨mul_nonneg hhi.1 (sub_nonneg.mpr hlo.2),
    hDom.trans (hMono (le_max_left _ _)),hDom.trans (hMono (le_max_right _ _))⟩

theorem effective_spoke_empty_right_normalized_centre
    (m : I→Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (R : Matrix I I ℝ) (a s : ℝ) (hM : ∀ i,0<offLifetimeTail (m i) s)
    (C : ℝ) (hC : 0≤C) (hR : ∀ i,columnAbs R i≤C) :
    effectiveEntryAbsSum
      (R*diagonal (fun i=>Real.exp a *
        (effectivePathSpokeCov (m i) a s/offLifetimeTail (m i) s))) ≤
      C*(Fintype.card I : ℝ)*Real.exp a := by
  let d := fun i=>Real.exp a*(effectivePathSpokeCov (m i) a s/offLifetimeTail (m i) s)
  have hP (i : I) : |d i|≤Real.exp a := by
    have H := effective_spoke_cov_nonnegative_le_either (m i) a s
    have hNon : 0≤d i := mul_nonneg (Real.exp_nonneg _) (div_nonneg H.1 (hM i).le)
    rw [abs_of_nonneg hNon]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ((div_le_one (hM i)).mpr H.2.2)
  have hId (i : I) : columnAbs (1 : Matrix I I ℝ) i≤1 := by
    classical
    exact le_of_eq (by simp [columnAbs,Matrix.one_apply,abs_ite])
  have h := effective_spoke_center_two_rims R 1 d hC (by norm_num : (0:ℝ)≤1) hR hId hP
  simpa only [Matrix.transpose_one,mul_one,mul_assoc] using h

#print axioms effective_spoke_empty_right_normalized_centre
end
end JSP960.TrueFourCycle
