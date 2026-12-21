module

public import TrueFourCycleEffectiveMixedGroupedActualABI
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- The neutral source has equal horizons, so its signed estimate gains one
phase exponential. No outer survival bound beyond the unit bound is needed. -/
theorem effective_mixed_neutral_unit_budget {h U B : ℝ}
    (hh : 0<h) (hU : 0≤U) (hB : 0≤B) (C : ℝ→ℝ) (hC : Continuous C)
    (hBound : ∀ v∈Icc 0 U, C (effectiveLinkPhysicalTime h v)≤B*h*Real.exp (-v)) :
    (∫ s in (0:ℝ)..effectiveLinkPhysicalTime h U,C s/(h*Real.exp (-U))) ≤
      (B/h)*Real.exp (2*U) := by
  apply effective_mixed_physical_to_normalized_budget hh hU hB _ (hC.div_const _)
  intro v hv
  have he : (Real.exp (-v))^2*Real.exp (U+v)*(h*Real.exp (-U))=h*Real.exp (-v) := by
    rw [sq,←Real.exp_add,←mul_assoc,←Real.exp_add]
    calc
      _ = h*(Real.exp (-v+-v+(U+v))*Real.exp (-U)) := by ring
      _ = _ := by rw [←Real.exp_add,show -v+-v+(U+v)+ -U= -v by ring]
  apply (div_le_iff₀ (mul_pos hh (Real.exp_pos _))).mpr
  have he' : B*(Real.exp (-v))^2*Real.exp (U+v)*(h*Real.exp (-U))=B*h*Real.exp (-v) := by
    calc
      _ = B*((Real.exp (-v))^2*Real.exp (U+v)*(h*Real.exp (-U))) := by ring
      _ = _ := by rw [he]; ring
  rw [he']
  exact hBound v hv

theorem effective_mixed_active_neutral_budget {h U A B : ℝ}
    (hh : 0<h) (hU : 0≤U) (hB : 0≤B) (P C : ℝ→ℝ) (hP : Continuous P) (hC : Continuous C)
    (hPBound : ∀ v∈Icc 0 U,P (effectiveLinkPhysicalTime h v)≤
      A*h*Real.exp (-U)*(Real.exp (-v))^2*Real.exp (2*U))
    (hCBound : ∀ v∈Icc 0 U,C (effectiveLinkPhysicalTime h v)≤B*h*Real.exp (-v)) :
    (∫ s in (0:ℝ)..effectiveLinkPhysicalTime h U,(P s+C s)/(h*Real.exp (-U))) ≤
      ((A*U+B)/h)*Real.exp (2*U) := by
  have hFirst := effective_mixed_two_source_normalized_budget hh hU P (fun _=>0)
    hP continuous_const (fun v hv=>by simpa only [mul_zero,add_zero] using hPBound v hv)
  simp only [mul_zero,add_zero] at hFirst
  have hSecond := effective_mixed_neutral_unit_budget hh hU hB C hC hCBound
  simp only [add_div]
  rw [intervalIntegral.integral_add ((hP.div_const _).intervalIntegrable _ _)
    ((hC.div_const _).intervalIntegrable _ _)]
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

#print axioms effective_mixed_active_neutral_budget
end
end JSP960.TrueFourCycle

