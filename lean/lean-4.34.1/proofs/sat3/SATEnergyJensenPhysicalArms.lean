module

public import SATEnergyJensenScalarSeries
public import SATEnergyTrueArmJensen
@[expose] public section

/-! Use the actual independent Poisson arms: condition on D first, apply
the true Jensen bound to A, then integrate D. Only the resulting field
marginal V is stationary; A and V were never made independent. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def cubeDerivativeRead (t z : ℝ) : ℝ := ((1-z)/(1-t*z))^3

def actualArmScalar (a : UnitInterval×UnitInterval) : UnitInterval := report a.2 a.1

theorem actualArmScalar_value (a : UnitInterval×UnitInterval) :
    (actualArmScalar a).val=fieldV a.1.val a.2.val := by
  change (1-a.2.val)*a.1.val/(a.2.val+a.1.val-a.2.val*a.1.val)=_
  unfold fieldV fieldW
  congr 1; ring

theorem actualArmScalar_measurable : Measurable actualArmScalar :=
  report_meas.comp measurable_swap

def actualSquaredBracket (t : ℝ) (a : UnitInterval×UnitInterval) : ℝ :=
  ordinaryDerivativeRead t (actualArmScalar a).val+
    a.1.val*cubeDerivativeRead t (actualArmScalar a).val

def witnessSquaredBracket (t z : ℝ) : ℝ :=
  ordinaryDerivativeRead t z+(308/1000:ℝ)*dilutedDerivativeRead t z

theorem cubeDerivativeRead_range {t z : ℝ} (ht : t∈Set.Ico 0 1) (hz : z∈Set.Icc 0 1) :
    cubeDerivativeRead t z ∈ Set.Icc 0 1 := by
  have hD : 0<1-t*z := sub_pos.mpr ((mul_le_of_le_one_right ht.1 hz.2).trans_lt ht.2)
  have hq : (1-z)/(1-t*z)∈Set.Icc 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hz.2) hD.le,(div_le_one hD).mpr ?_⟩
    linarith only [mul_le_of_le_one_left hz.1 ht.2.le]
  exact ⟨pow_nonneg hq.1 _,pow_le_one₀ hq.1 hq.2⟩

theorem ordinaryDerivativeRead_range {t z : ℝ} (ht : t∈Set.Ico 0 1) (hz : z∈Set.Icc 0 1) :
    ordinaryDerivativeRead t z∈Set.Icc 0 (1/(1-t)^2) := by
  have h1 : 0<1-t := sub_pos.mpr ht.2
  have h := mul_le_of_le_one_right ht.1 hz.2
  have hDen : 1-t≤1-t*z := sub_le_sub_left h _
  have hpos : 0<1-t*z := h1.trans_le hDen
  refine ⟨div_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _),?_⟩
  calc
    _ ≤ 1/(1-t*z)^2 := div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right hz.1 (by linarith [hz.1] : 1-z≤1)).trans hz.2) (sq_nonneg _)
    _ ≤ _ := one_div_le_one_div_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le hDen 2)

theorem actual_squared_bracket_bound (ρ : Law) {d t : ℝ}
    (hd : (640017/100000:ℝ)≤d) (ht : t∈Set.Ico 0 1)
    (h1 : (4291990799/10000000000:ℝ)≤moment ρ 1)
    (h2 : (2672612650/10000000000:ℝ)≤moment ρ 2)
    (h1' : moment ρ 1<1) (hRegular : ∀ᵐ x ∂ρ.toMeasure,x.val<1)
    (hStationary : scalar d ρ=ρ) :
    let A := armPrior d ρ
    (∫ a,actualSquaredBracket t a ∂independent A A) ≤
      ∫ z : UnitInterval,witnessSquaredBracket t z.val ∂ρ.toMeasure := by
  let A := armPrior d ρ
  let μ := A.toMeasure
  let f := fun a : UnitInterval×UnitInterval =>
    a.1.val*cubeDerivativeRead t (actualArmScalar a).val
  let g := fun a : UnitInterval×UnitInterval =>
    (308/1000:ℝ)*dilutedDerivativeRead t (actualArmScalar a).val
  let o := fun a : UnitInterval×UnitInterval => ordinaryDerivativeRead t (actualArmScalar a).val
  have mf : Measurable f := by
    unfold f cubeDerivativeRead
    have hV := measurable_subtypeVal.comp actualArmScalar_measurable
    fun_prop
  have mg : Measurable g := by
    unfold g dilutedDerivativeRead warp warpDenom
    have hV := measurable_subtypeVal.comp actualArmScalar_measurable
    fun_prop
  have mo : Measurable o := by
    unfold o ordinaryDerivativeRead
    have hV := measurable_subtypeVal.comp actualArmScalar_measurable
    fun_prop
  have hf : Integrable f (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (.of_forall fun a => ?_)
    have hz := cubeDerivativeRead_range ht (actualArmScalar a).property
    rw [Real.norm_of_nonneg (mul_nonneg a.1.property.1 hz.1)]
    exact (mul_le_of_le_one_right a.1.property.1 hz.2).trans a.1.property.2
  have hg : Integrable g (μ.prod μ) := by
    refine (integrable_const (308/1000:ℝ)).mono' mg.aestronglyMeasurable (.of_forall fun a => ?_)
    have hz := cubeDerivativeRead_range ht (warp_unit (by norm_num : 0<witnessQ) (actualArmScalar a).property)
    change ‖(308/1000:ℝ)*cubeDerivativeRead t (warp witnessQ (actualArmScalar a).val)‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤308/1000) hz.1)]
    exact mul_le_of_le_one_right (by norm_num) hz.2
  have ho : Integrable o (μ.prod μ) := by
    refine (integrable_const (1/(1-t)^2)).mono' mo.aestronglyMeasurable (.of_forall fun a => ?_)
    have hz := ordinaryDerivativeRead_range ht (actualArmScalar a).property
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  have hInner : (∫ a,f a ∂μ.prod μ) ≤ ∫ a,g a ∂μ.prod μ := by
    rw [integral_prod_symm _ hf,integral_prod_symm _ hg]
    apply integral_mono_ae hf.integral_prod_right hg.integral_prod_right
    filter_upwards [positive_arm_of_regular ρ d hRegular] with D hD
    have hj := fieldV_trueArm_Jensen hd ρ h1 h2 h1' ⟨hD,D.property.2⟩ ⟨ht.1,ht.2.le⟩
    dsimp only at hj
    unfold f g cubeDerivativeRead dilutedDerivativeRead
    simp_rw [actualArmScalar_value,integral_const_mul]
    exact hj
  have hMap : Measure.map actualArmScalar (μ.prod μ)=ρ.toMeasure := by
    have he : actualArmScalar=(Function.uncurry report) ∘ Prod.swap := rfl
    rw [he,← Measure.map_map report_meas measurable_swap,
      (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).map_eq]
    exact congrArg ProbabilityMeasure.toMeasure hStationary
  change (∫ a,o a+f a ∂μ.prod μ)≤_
  rw [integral_add ho hf]
  refine (add_le_add_right hInner _).trans_eq ?_
  rw [← integral_add ho hg]
  have h : Measurable (fun z : UnitInterval => witnessSquaredBracket t z.val) := by
    unfold witnessSquaredBracket ordinaryDerivativeRead dilutedDerivativeRead warp warpDenom
    fun_prop
  calc
    _ = ∫ z : UnitInterval,witnessSquaredBracket t z.val ∂(μ.prod μ).map actualArmScalar :=
      (integral_map actualArmScalar_measurable.aemeasurable h.aestronglyMeasurable).symm
    _ = _ := by rw [hMap]

#print axioms actual_squared_bracket_bound
end Response.SATModel.EnergyBridge