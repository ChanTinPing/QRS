module

public import SATReverseActualJointPrice
public import SATReverseActualBitDisclosure
@[expose] public section

/-! For a fixed forward cavity, charge the two-child masked comparison
under the full old shape law. The price uses the true bit mass and
true forward normalizer, but no division by either. The comparison
retains the bit and uses no hidden report beyond the visible mask. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def oldJointCell (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k) :=
  reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)

def cutRead (n : ℕ) (p : FieldWindow n) := (windowField n p).val

theorem jointMasked_refresh_bill (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (hij : i≠j) (b : Bool)
    (hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)≠0) :
    reverseRefreshBill ξ x
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (dualMaskedShapeCell k d s lab i j))
      (cutRead (k+d)) b ≤
    reverseRefreshFactor ξ x *
      ∫⁻ p,jointPhysicalCost k d s i j p ∂physicalJointSource k d s lab i := by
  let η := (bareWindowLaw (k+d)).toMeasure
  let S := oldJointCell k d s lab
  let T := dualMaskedShapeCell k d s lab i j
  have hST : S ⊆ T := by
    intro z hz
    exact ⟨lab,hz,fun _ _ _=>rfl⟩
  have hs : MeasurableSet S := reportFibre_measurable (readBareShape_measurable _) _
  have ht : MeasurableSet T := dualMaskedShapeCell_measurable k d s lab i j
  have hAC : ProbabilityTheory.cond η S ≪ ProbabilityTheory.cond η T := by
    rw [← Set.inter_eq_right.mpr hST,← cond_cond_eq_cond_inter ht hs]
    exact ProbabilityTheory.cond_absolutelyContinuous
  let K := jointOracle i j (id ∘ cutWindow k d s)
  have hK : Measurable K := jointOracle_measurable i j (measurable_id.comp (cutWindow_measurable k d s))
  let μ := physicalJointSource k d s lab i
  obtain ⟨hL,hR⟩ := actual_joint_refresh_marginals k d s lab i j hij hOld id measurable_id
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

def jointOldBill (ξ : Measure A) (x : A→InteriorField)
    (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) (b : Bool) : ℝ≥0∞ :=
  ∑' lab : ShapeLeaves d s→BareShape k,
    (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab) *
      reverseRefreshBill ξ x
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (dualMaskedShapeCell k d s lab i j))
        (cutRead (k+d)) b

theorem jointOldBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) (hij : i≠j) (b : Bool) :
    jointOldBill ξ x k d s i j b ≤ reverseRefreshFactor ξ x * jointOldPrice k d s i j := by
  unfold jointOldBill jointOldPrice
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun lab=>?_
  rw [mul_left_comm]
  by_cases hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)=0
  · rw [hOld,zero_mul]
    exact zero_le
  exact mul_le_mul' le_rfl (jointMasked_refresh_bill ξ hx hH h8 k d s lab i j hij b hOld)

#print axioms jointMasked_refresh_bill
#print axioms jointOldBill_bound
end Response.SATModel.ReverseReport
