module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicatePhaseDisintegrate
public import TrueFourCycleEffectiveSignedResourceProxyPathArmLocalCongr
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- The measured arm needs the unit bound only on [0,U]. The
phase-clipped extension is used in the proof, not in the actual
ordered overlap or its exterior convolution. -/
theorem effective_proxy_duplicate_phase_disintegrate_local {p q : ℕ}
    (w : Fin (p+(q+1))→ℝ→ℝ) (hM : ∀ i,Measurable (w i))
    {U : ℝ} (hU : 0≤U) (hW : ∀ i t,t∈Icc 0 U→|w i t|≤1) :
    let L := fun (i : Fin p)=>w (Fin.castAdd (q+1) i)
    let R := fun (j : Fin (q+1))=>w (Fin.natAdd p j)
    effectiveArmOrderedConvolution w 0 U =
      ∫ y,(∏ j,R j (y j))*effectiveArmOrderedConvolution L (y 0) U
          ∂effectiveOrderedPhaseMeasure (q+1) U := by
  intro L R
  let c : ℝ→ℝ := fun t=>max 0 (min t U)
  let g := fun i t=>w i (c t)
  have hc (t : ℝ) : c t∈Icc 0 U := by
    exact ⟨le_max_left _ _,max_le hU (min_le_right _ _)⟩
  have he (t : ℝ) (ht : t∈Icc 0 U) : c t=t := by
    unfold c
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have hcM : Measurable c := (continuous_const.max (continuous_id.min continuous_const)).measurable
  have hEq : effectiveArmOrderedConvolution w 0 U=effectiveArmOrderedConvolution g 0 U :=
    effective_proxy_arm_convolution_local_congr w g hU (fun i t ht=>by rw [show g i t=w i (c t) from rfl,he t ht])
  rw [hEq,effective_proxy_duplicate_phase_disintegrate g (fun i=>(hM i).comp hcM)
    (fun i t=>hW i (c t) (hc t)) hU]
  apply integral_congr_ae
  have hY : ∀ᵐ y ∂effectiveOrderedPhaseMeasure (q+1) U,
      EffectiveOrderedMarkWindow y (q+1) 0 U := by
    unfold effectiveOrderedPhaseMeasure
    exact ae_restrict_mem (effective_ordered_arm_window_measurable 0 U)
  filter_upwards [hY] with y hy
  have hY' (j : Fin (q+1)) : y j∈Icc 0 U :=
    ⟨(hy.2 j j.isLt).le,(hy.1.1 j j.isLt).le⟩
  have hR : (∏ j,g (Fin.natAdd p j) (y j))=∏ j,R j (y j) := by
    apply Finset.prod_congr rfl
    intro j _
    change w (Fin.natAdd p j) (c (y j))=_
    rw [he _ (hY' j)]
  have hL : effectiveArmOrderedConvolution (fun i=>g (Fin.castAdd (q+1) i)) (y 0) U=
      effectiveArmOrderedConvolution L (y 0) U := by
    apply effective_proxy_arm_convolution_local_congr _ _ (hY' 0).2
    intro i t ht
    change w (Fin.castAdd (q+1) i) (c t)=_
    rw [he t ⟨(hY' 0).1.trans ht.1,ht.2⟩]
  rw [hR,hL]

#print axioms effective_proxy_duplicate_phase_disintegrate_local
end
end JSP960.TrueFourCycle
