module

public import SATReverseActualJointSummable
@[expose] public section

/-! The other distance parity: one hidden child, same conditional
bit. Sum under the original shape law, not the masked one. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

theorem singleMasked_refresh_bill (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) (b : Bool)
    (hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)≠0) :
    reverseRefreshBill ξ x
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (physicalMaskedShapeCell k d s lab i))
      (cutRead (k+d)) b ≤
    reverseRefreshFactor ξ x *
      ∫⁻ p,exactPhysicalPairCost k d s i p ∂physicalWindowRefreshSource k d s lab i := by
  let η := (bareWindowLaw (k+d)).toMeasure
  let S := oldJointCell k d s lab
  let T := physicalMaskedShapeCell k d s lab i
  have hST : S ⊆ T := fullShape_sub_masked k d s lab i
  have hs : MeasurableSet S := reportFibre_measurable (readBareShape_measurable _) _
  have ht : MeasurableSet T := physicalMaskedShapeCell_measurable k d s lab i
  have hAC : ProbabilityTheory.cond η S ≪ ProbabilityTheory.cond η T := by
    rw [← Set.inter_eq_right.mpr hST,← cond_cond_eq_cond_inter ht hs]
    exact ProbabilityTheory.cond_absolutelyContinuous
  let K := refreshOraclePair i (id ∘ cutWindow k d s)
  have hK : Measurable K := refreshOraclePair_measurable i (measurable_id.comp (cutWindow_measurable k d s))
  let μ := physicalWindowRefreshSource k d s lab i
  obtain ⟨hL,hR⟩ := exact_physical_window_refresh_of_live k d s lab i hOld id measurable_id
  rw [Measure.map_map measurable_fst hK,Measure.map_id] at hL
  rw [Measure.map_map measurable_snd hK,Measure.map_id] at hR
  have hl : MeasurePreserving (Prod.fst ∘ K) μ (ProbabilityTheory.cond η S) :=
    ⟨measurable_fst.comp hK,hL⟩
  have hr : MeasurePreserving (Prod.snd ∘ K) μ (ProbabilityTheory.cond η T) :=
    ⟨measurable_snd.comp hK,hR⟩
  have hN : IsProbabilityMeasure (ProbabilityTheory.cond η S) := cond_isProbabilityMeasure hOld
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hl.measurable.aemeasurable).mp
    (by rw [hl.map_eq]; exact hN)
  have hY : Measurable (cutRead (k+d)) := measurable_subtypeVal.comp (windowField_meas _)
  exact reverseRefreshBill_bound ξ hx hH h8 hl hr hAC hY
    (fun z=>(windowField (k+d) z).property) b

def singleOldBill (ξ : Measure A) (x : A→InteriorField)
    (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) (b : Bool) : ℝ≥0∞ :=
  ∑' lab : ShapeLeaves d s→BareShape k,
    (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab) *
      reverseRefreshBill ξ x
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (physicalMaskedShapeCell k d s lab i))
        (cutRead (k+d)) b

theorem singleOldBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) (b : Bool) :
    singleOldBill ξ x k d s i b ≤ reverseRefreshFactor ξ x * (actualShapeMass d s * singleLeafFee Boundary.prior.toMeasure (fixedRootScalar d s) i) := by
  unfold singleOldBill fixedRootScalar
  rw [← refresh_paid_to_scalar k d s i]
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun lab=>?_
  rw [mul_left_comm]
  by_cases hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)=0
  · rw [hOld,zero_mul]
    exact zero_le
  exact mul_le_mul' le_rfl (singleMasked_refresh_bill ξ hx hH h8 k d s lab i b hOld)

def actualSingleReadBill (ξ : Measure A) (x : A→InteriorField) (k d : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' s : BareShape d,∑ i : ShapeLeaves d s, singleOldBill ξ x k d s i b

theorem actualSingleReadBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) (k d : ℕ) (b : Bool) :
    actualSingleReadBill ξ x k d b ≤ reverseRefreshFactor ξ x * actualPairedResample_byShape d := by
  unfold actualSingleReadBill actualPairedResample_byShape
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun s=>?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>singleOldBill_bound ξ hx hH h8 k d s i b

#print axioms singleMasked_refresh_bill
#print axioms singleOldBill_bound
#print axioms actualSingleReadBill_bound
end Response.SATModel.ReverseReport
