module

public import TrueFourCycleRestorePrivateGateFactor
public import TrueFourCycleEffectiveDeadlineRectangle
public import TrueFourCycleRestorePrivateScoreIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

theorem restore_heterogeneous_chord_tail_measurable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Measurable (offLifetimeTail ρ) := by
  apply Antitone.measurable
  intro a b hab
  unfold offLifetimeTail
  refine ENNReal.toReal_mono ?_ (measure_mono (Set.Ioi_subset_Ioi hab))
  exact measure_ne_top _ _

/-- With both true gates enabled, zero-center interaction uses the
    four terminal survivors once and the single chord at max(t,s).
    The two independent gate marks are not duplicated chord clocks. -/
theorem restore_private_interaction_inner_mean (ν : Fin 4→Measure ℝ) (ρ : Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)] [IsProbabilityMeasure ρ]
    (t s : ℝ) (ht : t≤1) (hs : s≤1) (before : Bool) :
    (∫ z : (Fin 4→ℝ)×ℝ,
      restoreRimInteraction 0 (restoreRealBit (1<z.1 0)) (restoreRealBit (1<z.1 1))
        (restoreRealBit (1<z.1 2)) (restoreRealBit (1<z.1 3))
        (decide (restorePrivateLeft z.1 z.2 t)) (decide (restorePrivateRight z.1 z.2 s)) before
        ∂((Measure.pi ν).prod ρ)) =
      (∏ i,offLifetimeTail (ν i) 1)*offLifetimeTail ρ (max t s) := by
  let E : Set ((Fin 4→ℝ)×ℝ) := (Set.univ.pi (fun _ : Fin 4=>Ioi (1:ℝ)))×ˢ Ioi (max t s)
  have hM : MeasurableSet E := (MeasurableSet.univ_pi fun _=>measurableSet_Ioi).prod measurableSet_Ioi
  have hEvent (z : (Fin 4→ℝ)×ℝ) : (∀ i,1<z.1 i) ∧ max t s<z.2 ↔ z∈E := by
    simp [E,Set.mem_pi]
  have hEq (z : (Fin 4→ℝ)×ℝ) :
      restoreRealBit ((∀ i,1<z.1 i) ∧ max t s<z.2)=E.indicator (fun _=>(1:ℝ)) z := by
    rw [hEvent]
    by_cases hz : z∈E <;> simp [restoreRealBit,hz]
  simp_rw [restore_private_interaction_at_marks _ _ _ _ ht hs before,hEq]
  rw [MeasureTheory.integral_indicator hM,setIntegral_const,smul_eq_mul,mul_one]
  change (((Measure.pi ν).prod ρ) E).toReal=_
  unfold E offLifetimeTail
  rw [Measure.prod_prod,Measure.pi_pi,ENNReal.toReal_mul,ENNReal.toReal_prod]

/-- There is no longitudinal approximation in this phase integration.
    Continuity only on the physical window suffices and no claim is made
    about the sentinel's atom outside it. -/
theorem restore_private_chord_mean_window (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hC : ContinuousOn (offLifetimeTail ρ) (Icc (0:ℝ) 1)) :
    (∫ z : ℝ×ℝ,offLifetimeTail ρ (max z.1 z.2) ∂(clockMeasure.prod clockMeasure)) =
      2*(∫ t in (0:ℝ)..1,t*offLifetimeTail ρ t) := by
  let f := offLifetimeTail ρ ∘ rawProxyUnitClip
  have hf : Continuous f := hC.comp_continuous raw_proxy_unit_clip_continuous raw_proxy_unit_clip_mem
  calc
    _ = ∫ z : ℝ×ℝ,f (max z.1 z.2) ∂(clockMeasure.prod clockMeasure) := by
      apply integral_congr_ae
      filter_upwards [native_source_unit_square_both] with z hz
      have hM : max z.1 z.2∈Icc (0:ℝ) 1 :=
        ⟨hz.1.1.le.trans (le_max_left _ _),max_le hz.1.2 hz.2.2⟩
      simp [f,raw_proxy_unit_clip_eq hM]
    _ = 2*(∫ t in (0:ℝ)..1,t*f t) := restore_two_mark_max f hf
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp [f,raw_proxy_unit_clip_eq (Ioc_subset_Icc_self ht)]

end
end JSP960.TrueFourCycle
