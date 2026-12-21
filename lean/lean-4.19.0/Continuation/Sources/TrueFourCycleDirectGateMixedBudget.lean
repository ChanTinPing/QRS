module

public import BookSingleSurvivalOffPathTiming
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.WitnessMass
noncomputable section

/-- Integrate the three mixed-horizon bound, allowing a separately paid exception. -/
theorem direct_gate_mixed_budget {D C β : ℝ} (hD : 0<D)
    (M E : ℝ→ℝ)
    (hM : IntegrableOn M (Ioc (0:ℝ) 1))
    (hE : IntegrableOn E (Ioc (0:ℝ) 1))
    (h : ∀ t∈Ioc (0:ℝ) 1,M t≤C*β*weight D t+E t) :
    (∫ t in Ioc (0:ℝ) 1,M t)≤C*β*timeBudget D+(∫ t in Ioc (0:ℝ) 1,E t) := by
  have hW : IntegrableOn (weight D) (Ioc (0:ℝ) 1) :=
    (weight_continuousOn hD.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hW' : (∫ t in Ioc (0:ℝ) 1,weight D t) = timeBudget D := by
    rw [←weight_intervalIntegral hD, intervalIntegral.integral_of_le (by norm_num)]
  have hK : IntegrableOn (fun t=>C*β*weight D t) (Ioc (0:ℝ) 1) := hW.const_mul _
  refine (setIntegral_mono_on hM (hK.add hE) measurableSet_Ioc h).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hK hE,integral_const_mul,hW']

#print axioms direct_gate_mixed_budget
end
end JSP960.TrueFourCycle
