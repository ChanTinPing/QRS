module

public import SATReverseActualSiblingDisclosure
@[expose] public section

/-! Read any fixed unchanged sibling next to a variable half;
both single and double physical updates now act inside a product
on the same source. Sum over the old shapes on the updated side. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

theorem sibling_jointMasked_refresh_bill (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1)
    (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (hij : i≠j) (b : Bool)
    (hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)≠0) :
    siblingRefreshBill ξ x θ z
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
  exact siblingRefreshBill_bound ξ hx hH h8 θ hz hZ hl hr hAC hY
    (fun z=>(windowField (k+d) z).property) b

def sibling_jointOldBill (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ)
    (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) (b : Bool) : ℝ≥0∞ :=
  ∑' lab : ShapeLeaves d s→BareShape k,
    (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab) *
      siblingRefreshBill ξ x θ z
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (dualMaskedShapeCell k d s lab i j))
        (cutRead (k+d)) b

theorem sibling_jointOldBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1)
    (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) (hij : i≠j) (b : Bool) :
    sibling_jointOldBill ξ x θ z k d s i j b ≤ reverseRefreshFactor ξ x * jointOldPrice k d s i j := by
  unfold sibling_jointOldBill jointOldPrice
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun lab=>?_
  rw [mul_left_comm]
  by_cases hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)=0
  · rw [hOld,zero_mul]
    exact zero_le
  exact mul_le_mul' le_rfl (sibling_jointMasked_refresh_bill ξ hx hH h8 θ hz hZ k d s lab i j hij b hOld)

theorem sibling_singleMasked_refresh_bill (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1)
    (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) (b : Bool)
    (hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)≠0) :
    siblingRefreshBill ξ x θ z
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
  exact siblingRefreshBill_bound ξ hx hH h8 θ hz hZ hl hr hAC hY
    (fun z=>(windowField (k+d) z).property) b

def sibling_singleOldBill (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ)
    (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) (b : Bool) : ℝ≥0∞ :=
  ∑' lab : ShapeLeaves d s→BareShape k,
    (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab) *
      siblingRefreshBill ξ x θ z
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab))
        (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (physicalMaskedShapeCell k d s lab i))
        (cutRead (k+d)) b

theorem sibling_singleOldBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1)
    (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) (b : Bool) :
    sibling_singleOldBill ξ x θ z k d s i b ≤ reverseRefreshFactor ξ x * (actualShapeMass d s * singleLeafFee Boundary.prior.toMeasure (fixedRootScalar d s) i) := by
  unfold sibling_singleOldBill fixedRootScalar
  rw [← refresh_paid_to_scalar k d s i]
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun lab=>?_
  rw [mul_left_comm]
  by_cases hOld : (bareWindowLaw (k+d)).toMeasure (oldJointCell k d s lab)=0
  · rw [hOld,zero_mul]
    exact zero_le
  exact mul_le_mul' le_rfl (sibling_singleMasked_refresh_bill ξ hx hH h8 θ hz hZ k d s lab i b hOld)

def sibling_actualSingleReadBill (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ) (k d : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' s : BareShape d,∑ i : ShapeLeaves d s, sibling_singleOldBill ξ x θ z k d s i b

theorem sibling_actualSingleReadBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1) (k d : ℕ) (b : Bool) :
    sibling_actualSingleReadBill ξ x θ z k d b ≤ reverseRefreshFactor ξ x * actualPairedResample_byShape d := by
  unfold sibling_actualSingleReadBill actualPairedResample_byShape
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun s=>?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>sibling_singleOldBill_bound ξ hx hH h8 θ hz hZ k d s i b

def sibling_actualJointReadBill (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ) (k d : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' s : BareShape (d+1),∑ a : OddLeafAddress d s,
     sibling_jointOldBill ξ x θ z k (d+1) s (oddLeafPair d s (a,false)) (oddLeafPair d s (a,true)) b

theorem sibling_actualJointReadBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1) (k d : ℕ) (b : Bool) :
    sibling_actualJointReadBill ξ x θ z k d b ≤ reverseRefreshFactor ξ x * actualOddResample d := by
  rw [← actualJointReadPrice_eq k d]
  unfold sibling_actualJointReadBill actualJointReadPrice
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun s=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _=>sibling_jointOldBill_bound ξ hx hH h8 θ hz hZ k (d+1) s _ _ ?_ b
  exact (oddLeafPair d s).injective.ne (by simp)

def sibling_variableReverseSeries (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ)
    (k l : ℕ→ℕ) : ℝ≥0∞ :=
  ∑ b : Bool, ((∑' d,sibling_actualSingleReadBill ξ x θ z (k d) d b)+
    (∑' d,sibling_actualJointReadBill ξ x θ z (l d) d b))

theorem sibling_variableReverseSeries_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (θ : Measure V) [IsProbabilityMeasure θ] {z : V→ℝ} (hz : Measurable z) (hZ : ∀ u,z u∈Icc 0 1) (k l : ℕ→ℕ) :
    sibling_variableReverseSeries ξ x θ z k l ≤ reverseRefreshFactor ξ x * (2*variableReverseTotal) := by
  have h (b : Bool) :
      (∑' d,sibling_actualSingleReadBill ξ x θ z (k d) d b)+
      (∑' d,sibling_actualJointReadBill ξ x θ z (l d) d b) ≤ reverseRefreshFactor ξ x * variableReverseTotal := by
    unfold variableReverseTotal
    rw [mul_add,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact add_le_add ((_root_.tsum_le_tsum (α := ENNReal)) fun d=>sibling_actualSingleReadBill_bound ξ hx hH h8 θ hz hZ (k d) d b)
      ((_root_.tsum_le_tsum (α := ENNReal)) fun d=>sibling_actualJointReadBill_bound ξ hx hH h8 θ hz hZ (l d) d b)
  unfold sibling_variableReverseSeries
  rw [Fintype.sum_bool,two_mul,mul_add]
  exact add_le_add (h true) (h false)

#print axioms sibling_actualSingleReadBill_bound
#print axioms sibling_actualJointReadBill_bound
#print axioms sibling_variableReverseSeries_bound
end Response.SATModel.ReverseReport
