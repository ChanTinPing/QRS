module

public import SATEnergyPhysicalSlotEnvironment
public import SATEnergySquaredPathCertified
public import SATEnergyWeightedSlotRecord
@[expose] public section

/-! Put the validated real derivative certificate in the nonnegative
measure language needed for arbitrary finite Poisson path budgets. -/
set_option maxHeartbeats 450000
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge
open Response.SATModel

def ennWitnessWeight (x : UnitInterval) : ℝ≥0∞ := ENNReal.ofReal (witnessWeight x.val)

theorem ennWitnessWeight_measurable : Measurable ennWitnessWeight :=
  ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_subtypeVal).inv)

theorem ennWitnessWeight_ge_one (x : UnitInterval) (hx : x.val<1) : 1≤ennWitnessWeight x := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  simpa only [witnessWeight,one_div,inv_one] using
    (one_div_le_one_div_of_le (sub_pos.mpr hx) (by linarith only [x.property.1] : 1-x.val≤1))

theorem boundary_actualSlot_arms_positive :
    ∀ᵐ z ∂slopeSiblingLaw Boundary.prior Boundary.rate,0<z.2.1.val ∧ 0<z.2.2.val := by
  let A := armPrior Boundary.rate Boundary.prior
  have hA := positive_arm_of_regular Boundary.prior Boundary.rate Boundary.in_box.2.1.1
  have hP : ∀ᵐ z ∂independent A A,0<z.1.val ∧ 0<z.2.val :=
    (Measure.quasiMeasurePreserving_fst.ae hA).and (Measure.quasiMeasurePreserving_snd.ae hA)
  exact (Measure.quasiMeasurePreserving_snd (μ:=Boundary.prior.toMeasure) (ν:=independent A A)).ae hP

theorem actualMarkOutput_lt_one (x : UnitInterval) (hx : x.val<1) (b : Bool) :
    ∀ᵐ z ∂slopeSiblingLaw Boundary.prior Boundary.rate, (physicalMarkedReport b x z).val<1 := by
  filter_upwards [boundary_actualSlot_arms_positive] with z hz
  have ht := attackedArm_good (b:=z.1) hz.1 hx
  cases b
  · exact physical_direct_field_lt_one ht hz.2
  · exact physical_direct_field_lt_one hz.2 ht

theorem ennActualSquaredStep_mono_good (H K : UnitInterval→ℝ≥0∞)
    (h : ∀ x : UnitInterval,x.val<1 → H x≤K x)
    (x : UnitInterval) (hx : x.val<1) :
    ennActualSquaredStep Boundary.prior Boundary.rate H x ≤ ennActualSquaredStep Boundary.prior Boundary.rate K x := by
  unfold ennActualSquaredStep ennActualSignedStep
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
  · apply lintegral_mono_ae
    filter_upwards [actualMarkOutput_lt_one x hx false] with z hz
    exact mul_le_mul_of_nonneg_left (h _ hz) zero_le
  · apply lintegral_mono_ae
    filter_upwards [actualMarkOutput_lt_one x hx true] with z hz
    exact mul_le_mul_of_nonneg_left (h _ hz) zero_le

theorem ennActualSquaredStep_scaling (ρ : Law) (d : ℝ) (H : UnitInterval→ℝ≥0∞)
    (hH : Measurable H) (c : ℝ≥0∞) (x : UnitInterval) :
    ennActualSquaredStep ρ d (fun y => c*H y) x = c*ennActualSquaredStep ρ d H x := by
  have he (b : Bool) (z : UnitInterval×(UnitInterval×UnitInterval)) :
      actualWeightedSlot b (fun y=>c*H y) x z = c*actualWeightedSlot b H x z := by
    unfold actualWeightedSlot
    exact mul_left_comm _ _ _
  let μ := slopeSiblingLaw ρ d
  have hm (b : Bool) : Measurable (actualWeightedSlot b H x) := actualWeightedSlot_at_measurable b H hH x
  have hL (b : Bool) : (∫⁻ z,actualWeightedSlot b (fun y => c*H y) x z ∂μ) =
      c*(∫⁻ z,actualWeightedSlot b H x z ∂μ) :=
    (lintegral_congr (he b)).trans (lintegral_const_mul c (hm b))
  change 2*ENNReal.ofReal d*((∫⁻ z,actualWeightedSlot false (fun y=>c*H y) x z ∂μ)+
    (∫⁻ z,actualWeightedSlot true (fun y=>c*H y) x z ∂μ)) =
      c*(2*ENNReal.ofReal d*((∫⁻ z,actualWeightedSlot false H x z ∂μ)+
        (∫⁻ z,actualWeightedSlot true H x z ∂μ)))
  rw [hL false,hL true,← mul_add,mul_left_comm]

theorem measured_squared_witness_eq (x : UnitInterval) (hx : x.val<1) :
    ennActualSquaredStep Boundary.prior Boundary.rate ennWitnessWeight x =
      ENNReal.ofReal (actualSquaredPathStep Boundary.prior Boundary.rate witnessWeight x.val) := by
  let M := slopeSiblingLaw Boundary.prior Boundary.rate
  let G := fun z : UnitInterval×(UnitInterval×UnitInterval) =>
    (slopePairAt z).1.slope x.val^2*witnessWeight ((slopePairAt z).1.eval x.val)+
    (slopePairAt z).2.slope x.val^2*witnessWeight ((slopePairAt z).2.eval x.val)
  let F := fun z => actualRelativeRead x.val z
  have hx' : x.val∈Set.Ico 0 1 := ⟨x.property.1,hx⟩
  have hEq : G=ᵐ[M]F := by
    filter_upwards [boundary_actualSlot_arms_positive] with z hz
    exact mul_left_cancel₀ (sub_ne_zero.mpr hx.ne.symm) (actual_relative_pointwise hx' z hz.1 hz.2)
  have hF : Measurable F := by
    unfold F actualRelativeRead actualSquaredBracket ordinaryDerivativeRead cubeDerivativeRead
    have hV := (measurable_subtypeVal.comp actualArmScalar_measurable).comp
      (measurable_snd : Measurable (fun z : UnitInterval×(UnitInterval×UnitInterval) => z.2))
    fun_prop
  have hFi : Integrable F M := by
    refine (integrable_const (1/(1-x.val)*(1/(1-x.val)^2+1))).mono'
      hF.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (actualRelativeRead_bound hx' z).1]
    exact (actualRelativeRead_bound hx' z).2
  have hGi := hFi.congr hEq.symm
  have hGnonneg : ∀ᵐ z ∂M,0≤G z := by
    filter_upwards [hEq] with z hz
    rw [hz]
    exact (actualRelativeRead_bound hx' z).1
  have he : (fun z =>
      actualWeightedSlot false ennWitnessWeight x z+actualWeightedSlot true ennWitnessWeight x z)
      =ᵐ[M] fun z => ENNReal.ofReal (G z) := by
    filter_upwards [boundary_actualSlot_arms_positive] with z hz
    have hP := actual_slot_mobius (x:=x) (b:=z.1) hz.1 hz.2 hx
    have h0 (q : UnitInterval) : 0≤witnessWeight q.val :=
      inv_nonneg.mpr (sub_nonneg.mpr q.property.2)
    change ENNReal.ofReal ((slopePairAt z).1.slope x.val^2) *
      ENNReal.ofReal (witnessWeight (physicalMarkedReport false x z).val) +
      ENNReal.ofReal ((slopePairAt z).2.slope x.val^2) *
      ENNReal.ofReal (witnessWeight (physicalMarkedReport true x z).val) = _
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (h0 _)) (mul_nonneg (sq_nonneg _) (h0 _))]
    have hP' : (physicalMarkedReport false x z).val=(slopePairAt z).1.eval x.val := hP.1.symm
    have hM' : (physicalMarkedReport true x z).val=(slopePairAt z).2.eval x.val := hP.2.symm
    rw [hP',hM']
  have hm : Measurable (actualWeightedSlot false ennWitnessWeight x) :=
    actualWeightedSlot_at_measurable false ennWitnessWeight ennWitnessWeight_measurable x
  have hd := Boundary.rate_mem
  unfold Field.Rates Field.lo Field.lower at hd
  have hdn : 0≤Boundary.rate := by linarith only [hd.1]
  unfold ennActualSquaredStep ennActualSignedStep actualSquaredPathStep
  change 2*ENNReal.ofReal Boundary.rate*
     ((∫⁻ z,actualWeightedSlot false ennWitnessWeight x z ∂M)+
      (∫⁻ z,actualWeightedSlot true ennWitnessWeight x z ∂M)) =
      ENNReal.ofReal (2*Boundary.rate*(∫ z,G z ∂M))
  have hL : ((∫⁻ z,actualWeightedSlot false ennWitnessWeight x z ∂M)+
      (∫⁻ z,actualWeightedSlot true ennWitnessWeight x z ∂M)) = ENNReal.ofReal (∫ z,G z ∂M) :=
    (lintegral_add_left hm _).symm.trans ((lintegral_congr_ae he).trans
      (ofReal_integral_eq_lintegral_ofReal hGi hGnonneg).symm)
  rw [hL,ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)*Boundary.rate),
    ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
  norm_num

theorem ennActualSquaredStep_witness_bound (x : UnitInterval) (hx : x.val<1) :
    ennActualSquaredStep Boundary.prior Boundary.rate ennWitnessWeight x ≤
      (996/1000:ℝ≥0∞)*ennWitnessWeight x := by
  rw [measured_squared_witness_eq x hx]
  have h := boundarySquaredPathStep_certified ⟨x.property.1,hx⟩
  have e := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤996/1000),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<1000),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at e

#print axioms ennActualSquaredStep_mono_good
#print axioms measured_squared_witness_eq
#print axioms ennActualSquaredStep_witness_bound
end Response.SATModel.EnergyBridge
