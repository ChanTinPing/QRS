module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseArmProduct
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateSuffixFubini
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 6000000 in
/-- A phase arm of length p+q+1 disintegrates at its final q+1
steps. Under the ordered overlap measure the preceding p steps are
an exact convolution from the first overlap phase to the horizon. -/
theorem effective_proxy_duplicate_phase_disintegrate {p q : ℕ}
    (w : Fin (p+(q+1))→ℝ→ℝ) (hM : ∀ i,Measurable (w i))
    (hW : ∀ i t,|w i t|≤1) {U : ℝ} (hU : 0≤U) :
    let L := fun (i : Fin p)=>w (Fin.castAdd (q+1) i)
    let R := fun (j : Fin (q+1))=>w (Fin.natAdd p j)
    effectiveArmOrderedConvolution w 0 U =
      ∫ y,(∏ j,R j (y j))*effectiveArmOrderedConvolution L (y 0) U
          ∂effectiveOrderedPhaseMeasure (q+1) U := by
  intro L R
  let μ := volume.restrict (Icc (0:ℝ) U)
  let e := effectiveSplitOrderedClock p (q+1)
  let f := fun z : Fin (p+(q+1))→ℝ=>if EffectiveOrderedMarkWindow z (p+(q+1)) 0 U
    then ∏ i,w i (z i) else 0
  have hI : Integrable f (Measure.pi fun _=>μ) := by
    have hMf : Measurable f := Measurable.ite (effective_ordered_arm_window_measurable 0 U)
      (Finset.measurable_prod _ (fun i _=>(hM i).comp (measurable_pi_apply i))) measurable_const
    apply Integrable.mono' (integrable_const (1:ℝ)) hMf.aestronglyMeasurable
    filter_upwards [] with z
    unfold f
    split
    · rw [Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_one (fun i _=>abs_nonneg _) (fun i _=>hW i _)
    · simp
  have hF (z : Fin (p+(q+1))→ℝ) :
      (∏ i,w i (z i)) = (∏ i,L i ((e z).1 i))*(∏ j,R j ((e z).2 j)) := by
    rw [Fin.prod_univ_add]
    all_goals
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        rw [show (e z).1 i=z (Fin.castAdd (q+1) i) from
          effectiveTapeCoordinateSplit_left finSumFinEquiv z i]
      · apply Finset.prod_congr rfl
        intro j _
        rw [show (e z).2 j=z (Fin.natAdd p j) from
          effectiveTapeCoordinateSplit_right finSumFinEquiv z j]
  have hI' : Integrable (fun z=>if EffectiveOrderedMarkWindow z (p+(q+1)) 0 U
      then (∏ i,L i ((e z).1 i))*(∏ j,R j ((e z).2 j)) else 0) (Measure.pi fun _=>μ) := by
    simpa only [f,hF] using hI
  rw [←effective_proxy_phase_arm_product_exact w hM hW le_rfl hU le_rfl]
  change (∫ z,f z ∂Measure.pi fun _=>μ)=_
  simp_rw [f,hF]
  rw [effective_proxy_duplicate_suffix_exact_fubini (fun _=>μ)
    (fun x=>∏ i,L i (x i)) (fun y=>∏ j,R j (y j)) 0 U hI']
  unfold effectiveOrderedPhaseMeasure
  rw [←integral_indicator (effective_ordered_arm_window_measurable 0 U)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : EffectiveOrderedMarkWindow y (q+1) 0 U
  · have ha : 0≤y 0 := (hy.2 (0:Fin (q+1)) (by simp)).le
    have hab : y 0≤U := (hy.1.1 (0:Fin (q+1)) (by simp)).le
    rw [if_pos hy,indicator_of_mem (show y∈{x | EffectiveOrderedMarkWindow x (q+1) 0 U} from hy)]
    congr 1
    exact effective_proxy_phase_arm_product_exact L (fun i=>hM _) (fun i=>hW _) ha hab le_rfl
  · simp [hy,indicator]

#print axioms effective_proxy_duplicate_phase_disintegrate
end
end JSP960.TrueFourCycle
