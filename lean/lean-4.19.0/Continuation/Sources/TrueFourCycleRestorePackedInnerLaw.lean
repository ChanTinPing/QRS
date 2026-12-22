module

public import TrueFourCycleRestorePackedThreeSectors
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Filter JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

theorem restore_named_probe_indicator_measurable (r : RestorePorts→Option ℝ) :
    Measurable (fun x : RestorePorts→ℝ=>restoreRealBit (restoreReadCuts r x)) := by
  have hS : MeasurableSet {x : RestorePorts→ℝ | restoreReadCuts r x} := by
    unfold restoreReadCuts
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    cases h : r i
    · simp [restoreReadCut]
    · simp [restoreReadCut,measurableSet_lt measurable_const (measurable_pi_apply i)]
  exact measurable_const.indicator hS

theorem restore_gate_polynomial_integrable (ν : RestorePorts→Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)] (K : Finset (Fin 4)) (c : ℝ)
    (gate : RestorePorts→Option ℝ) : Integrable (restorePhysicalProbeDelta K c gate) (Measure.pi ν) := by
  rw [funext (restore_probe_delta_signed_fold K c gate)]
  apply Integrable.neg
  apply integrable_finsetSum
  intro J _
  by_cases hJ : (J∩K).Nonempty
  · simp only [ite_eq_left hJ]
    apply Integrable.const_mul
    refine (integrable_const (1:ℝ)).mono' (restore_named_probe_indicator_measurable _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x=>by unfold restoreRealBit; split <;> simp
  · simp only [ite_eq_right hJ]
    exact integrable_const (0:ℝ)

def restoreFullInteractionCut (t s : ℝ) : RestorePorts→Option ℝ
  | .inl _ => some 1
  | .inr _ => some (max t s)

theorem restore_joint_full_cut_eval (z : RestorePorts→ℝ) (t s : ℝ) :
    restoreReadCuts (restoreFullInteractionCut t s) z ↔
      (∀ i : Fin 4,1<z (.inl i)) ∧ max t s<z (.inr ()) := by
  constructor
  · intro h
    exact ⟨fun i=>h (.inl i),h (.inr ())⟩
  · intro h i
    cases i with
    | inl i => exact h.1 i
    | inr i => cases i; exact h.2

/-- Fixed actual named marks, measured independent exterior
    lifetimes. Singles use their exact signed probe polynomials;
    replacing just the interaction's center incurs at most 4b and
    only when both initial physical faces exist in the prefix. -/
theorem restore_packed_inner_signed_mean (ν : RestorePorts→Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)] (l : Finset (Fin 4)) (c t s : ℝ)
    (hc : c∈Icc (0:ℝ) 1) (ht : t≤1) (hs : s≤1) (onL onR : Bool)
    (hMissing : ∀ᵐ z : RestorePorts→ℝ ∂(Measure.pi ν),∀ i∉l,z (.inl i)=0) :
    let μ := Measure.pi ν
    let P (z : RestorePorts→ℝ) :=
      restorePackedRimScore c (fun i=>decide (i∈l)) (fun i=>z (.inl i)) (z (.inr ())) t s onL onR
    let mL := if onL then restoreGateInnerPolynomial c restoreLeftPair (restoreGateProbe restoreLeftPair t)
      (fun i r=>restoreCutLaw (ν i) r) else 0
    let mR := if onR then restoreGateInnerPolynomial c restoreRightPair (restoreGateProbe restoreRightPair s)
      (fun i r=>restoreCutLaw (ν i) r) else 0
    let C := if onL && onR then ∏ i,restoreCutLaw (ν i) (restoreFullInteractionCut t s i) else 0
    |(∫ z,P z ∂μ)-(mL+mR+C)| ≤ (if onL && onR then 4*c else 0) := by
  intro μ P mL mR C
  let L (z : RestorePorts→ℝ) := if onL then
    restorePhysicalProbeDelta restoreLeftPair c (restoreGateProbe restoreLeftPair t) z else 0
  let R (z : RestorePorts→ℝ) := if onR then
    restorePhysicalProbeDelta restoreRightPair c (restoreGateProbe restoreRightPair s) z else 0
  let f (z : RestorePorts→ℝ) :=
    if onL && onR then restoreRealBit (restoreReadCuts (restoreFullInteractionCut t s) z) else 0
  let M (z : RestorePorts→ℝ) := L z+R z+f z
  let B := if onL && onR then 4*c else 0
  have hL : Integrable L μ := by
    cases h : onL <;> simp [L,h,restore_gate_polynomial_integrable,μ]
  have hR : Integrable R μ := by
    cases h : onR <;> simp [R,h,restore_gate_polynomial_integrable,μ]
  have hf : Integrable f μ := by
    by_cases h : onL && onR
    · refine (integrable_const (1:ℝ)).mono' ?_ ?_
      · simpa only [f,ite_eq_left h] using (restore_named_probe_indicator_measurable _).aestronglyMeasurable
      · exact Eventually.of_forall (fun z=>by simp only [f,ite_eq_left h]; unfold restoreRealBit; split <;> simp)
    · simp [f,h]
  have hM : Integrable M μ := (hL.add hR).add hf
  have hP : Integrable P μ := by
    have hRim (i : Fin 4) : Measurable (fun z : RestorePorts→ℝ => z (.inl i)) :=
      measurable_pi_apply (Sum.inl i : RestorePorts)
    have hChord : Measurable (fun z : RestorePorts→ℝ => z (.inr ())) :=
      measurable_pi_apply (Sum.inr () : RestorePorts)
    have hPmeas : Measurable P :=
      restore_packed_score_measurable (X:=RestorePorts→ℝ) c
        (fun i=>decide (i∈l)) (fun i z=>z (.inl i))
        (fun z=>z (.inr ())) (fun _=>t) (fun _=>s) onL onR hRim
        hChord measurable_const measurable_const
    refine (integrable_const (2:ℝ)).mono' hPmeas.aestronglyMeasurable
      (Eventually.of_forall fun z=>?_ )
    rw [Real.norm_eq_abs]
    exact (restore_packed_score_keeps_missing c l (fun i=>z (.inl i)) (z (.inr ())) t s onL onR hc).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hc.1 hc.2) (by norm_num : (0:ℝ)≤2)).trans_eq (mul_one _))
  have hmL : (∫ z,L z ∂μ)=mL := by
    cases h : onL
    · simp [L,mL,h]
    · simpa only [L,mL,h,ite_true,μ,restoreGateInnerPolynomial] using
        restore_probe_delta_integral ν restoreLeftPair c (restoreGateProbe restoreLeftPair t)
  have hmR : (∫ z,R z ∂μ)=mR := by
    cases h : onR
    · simp [R,mR,h]
    · simpa only [R,mR,h,ite_true,μ,restoreGateInnerPolynomial] using
        restore_probe_delta_integral ν restoreRightPair c (restoreGateProbe restoreRightPair s)
  have hC : (∫ z,f z ∂μ)=C := by
    by_cases h : onL && onR
    · simpa only [f,C,ite_eq_left h,μ] using restore_read_cuts_integral ν (restoreFullInteractionCut t s)
    · simp [f,C,h]
  have hPoint : ∀ᵐ z ∂μ,|P z-M z|≤B := by
    filter_upwards [hMissing] with z hz
    have hS := restore_packed_three_sectors l z c t s onL onR hz
    let x (i : Fin 4) := restoreRealBit (1<z (.inl i))
    let gl := onL && decide (restorePrivateLeft (fun i=>z (.inl i)) (z (.inr ())) t)
    let gr := onR && decide (restorePrivateRight (fun i=>z (.inl i)) (z (.inr ())) s)
    let h := decide (t<s)
    have hI : P z=L z+R z+restoreRimInteraction c (x 0) (x 1) (x 2) (x 3) gl gr h := hS
    have hZero : restoreRimInteraction 0 (x 0) (x 1) (x 2) (x 3) gl gr h=f z := by
      cases hl : onL <;> cases hr : onR
      · simp [f,hl,hr,gl,gr,restore_rim_interaction_zero]
      · simp [f,hl,hr,gl,gr,restore_rim_interaction_zero]
      · simp [f,hl,hr,gl,gr,restore_rim_interaction_zero]
      · simpa only [f,hl,hr,Bool.true_and,ite_true,gl,gr,restore_joint_full_cut_eval] using
          restore_private_interaction_at_marks (fun i=>z (.inl i)) (z (.inr ())) t s ht hs h
    rw [hI,show M z=L z+R z+f z from rfl,
      show ∀ a b c d : ℝ,a+b+c-(a+b+d)=c-d by intros; ring,←hZero]
    refine (restore_rim_interaction_center_error c _ _ _ _ gl gr h hc ?_ ?_ ?_ ?_).trans ?_
    · unfold x restoreRealBit; split <;> norm_num
    · unfold x restoreRealBit; split <;> norm_num
    · unfold x restoreRealBit; split <;> norm_num
    · unfold x restoreRealBit; split <;> norm_num
    · cases hl : onL <;> cases hr : onR <;> simp [gl,gr,B,hl,hr]
      split
      · exact le_rfl
      · exact mul_nonneg (by norm_num) hc.1
  have hh : (∫ z,M z ∂μ)=mL+mR+C := by
    have hSum : (∫ z,M z ∂μ) = (∫ z,L z+R z ∂μ)+(∫ z,f z ∂μ) :=
      integral_add (hL.add hR) hf
    have hPair : (∫ z,L z+R z ∂μ) = (∫ z,L z ∂μ)+(∫ z,R z ∂μ) := integral_add hL hR
    rw [hSum,hPair,hmL,hmR,hC]
  rw [←hh,←integral_sub hP hM]
  exact (abs_integral_le_integral_abs).trans ((integral_mono_ae (hP.sub hM).abs
    (integrable_const B) hPoint).trans_eq (by simp [B]))

end
end JSP960.TrueFourCycle
