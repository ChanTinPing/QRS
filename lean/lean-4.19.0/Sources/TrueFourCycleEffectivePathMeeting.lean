module

public import TrueFourCycleEffectivePathExpansion
@[expose] public section

/-! When two opposite path probes meet at one spoke, its actual
lifetime is charged once at the maximum of the two deadlines. Only
the independent comparator uses two copies. This gives the exact
fixed-topology sign before averaging any outside trees. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def offLifetimeTail (μ : Measure ℝ) (t : ℝ) : ℝ := (μ (Ioi t)).toReal

theorem shared_spoke_lifetime_mass (μ : Measure ℝ) (s t : ℝ) :
    μ (Ioi s ∩ Ioi t) = μ (Ioi (max s t)) := by
  congr 1
  ext x
  simp

theorem independent_spoke_lifetime_mass (μ : Measure ℝ) [SFinite μ] (s t : ℝ) :
    μ.prod μ (Ioi s ×ˢ Ioi t) = μ (Ioi s)*μ (Ioi t) := Measure.prod_prod _ _

theorem shared_spoke_centered_lifetime_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s t : ℝ) :
    0 ≤ offLifetimeTail μ (max s t) - offLifetimeTail μ s*offLifetimeTail μ t ∧
      offLifetimeTail μ (max s t) - offLifetimeTail μ s*offLifetimeTail μ t ≤
        offLifetimeTail μ (max s t) := by
  have h0 : ∀ u, 0 ≤ offLifetimeTail μ u := fun _ => ENNReal.toReal_nonneg
  have h1 (u : ℝ) : offLifetimeTail μ u ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ (Ioi u))).trans_eq (measure_univ : μ Set.univ = 1))
    simpa [offLifetimeTail] using h
  constructor
  · apply sub_nonneg.mpr
    rcases le_total s t with h | h
    · rw [max_eq_right h]
      exact mul_le_of_le_one_left (h0 t) (h1 s)
    · rw [max_eq_left h]
      exact mul_le_of_le_one_right (h0 s) (h1 t)
  · exact sub_le_self _ (mul_nonneg (h0 s) (h0 t))

theorem signed_path_meeting_coefficient {n k l : ℕ} (h : k+l=n) :
    (-1:ℝ)^k * (-1:ℝ)^l = (-1:ℝ)^n := by rw [← pow_add,h]

theorem signed_path_one_shared_factor_coefficient {n k l : ℕ} (h : k+l=n+1) :
    (-1:ℝ)^k * (-1:ℝ)^l = -((-1:ℝ)^n) := by rw [← pow_add,h,pow_succ,mul_neg_one]

end
end JSP960.TrueFourCycle

