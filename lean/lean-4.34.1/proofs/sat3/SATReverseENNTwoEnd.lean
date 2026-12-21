module

public import SATReverseActualIter
public import SATEnergyPhysicalSlotEnvironment
@[expose] public section

/-! Nonnegative-valued version for the actual Poisson Campbell measure.
It uses the same exact retained reports and local signed Jacobians. -/
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

def ennEndWeight (η : ℝ) (x : UnitInterval) : ℝ≥0∞ := ENNReal.ofReal (trueEndWeight η x.val)

theorem ennEndWeight_measurable (η : ℝ) : Measurable (ennEndWeight η) :=
  ENNReal.measurable_ofReal.comp ((trueEndWeight_meas η).comp measurable_subtypeVal)

theorem same_actual_arms_positive :
    ∀ᵐ z ∂slopeSiblingLaw Boundary.prior Boundary.rate,0<z.2.1.val ∧ 0<z.2.2.val := by
  let A := armPrior Boundary.rate Boundary.prior
  have hA := positive_arm_of_regular Boundary.prior Boundary.rate Boundary.in_box.2.1.1
  have hP : ∀ᵐ z ∂independent A A,0<z.1.val ∧ 0<z.2.val :=
    (Measure.quasiMeasurePreserving_fst.ae hA).and (Measure.quasiMeasurePreserving_snd.ae hA)
  exact (Measure.quasiMeasurePreserving_snd (μ:=Boundary.prior.toMeasure) (ν:=independent A A)).ae hP

theorem enn_twoEnd_eq (η : ℝ) (hη : 0≤η) (x : UnitInterval) (hx : x.val∈Ioo 0 1) :
    ennActualSquaredStep Boundary.prior Boundary.rate (ennEndWeight η) x =
      ENNReal.ofReal (trueStep (trueEndWeight η) x.val) := by
  let M := slopeSiblingLaw Boundary.prior Boundary.rate
  let G := signedRead (trueEndWeight η) x.val
  have hGi := signedRead_end_integrable η hx
  have hG (q : UnitInterval) : 0≤trueEndWeight η q.val :=
    add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr q.property.2)) (div_nonneg hη q.property.1)
  have he : (fun z =>
      actualWeightedSlot false (ennEndWeight η) x z+actualWeightedSlot true (ennEndWeight η) x z)
      =ᵐ[M] fun z => ENNReal.ofReal (G z) := by
    filter_upwards [same_actual_arms_positive] with z hz
    have hP := actual_slot_mobius (x:=x) (b:=z.1) hz.1 hz.2 hx.2
    change ENNReal.ofReal ((slopePairAt z).1.slope x.val^2) *
      ENNReal.ofReal (trueEndWeight η (physicalMarkedReport false x z).val) +
      ENNReal.ofReal ((slopePairAt z).2.slope x.val^2) *
      ENNReal.ofReal (trueEndWeight η (physicalMarkedReport true x z).val) = _
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hG _)) (mul_nonneg (sq_nonneg _) (hG _))]
    have hP' : (physicalMarkedReport false x z).val=(slopePairAt z).1.eval x.val := hP.1.symm
    have hM' : (physicalMarkedReport true x z).val=(slopePairAt z).2.eval x.val := hP.2.symm
    rw [hP',hM']
    rfl
  have hGn : ∀ᵐ z ∂M,0≤G z := by
    filter_upwards [same_actual_arms_positive] with z hz
    have hP := actual_slot_mobius (x:=x) (b:=z.1) hz.1 hz.2 hx.2
    have hP' : (physicalMarkedReport false x z).val=(slopePairAt z).1.eval x.val := hP.1.symm
    have hM' : (physicalMarkedReport true x z).val=(slopePairAt z).2.eval x.val := hP.2.symm
    unfold G signedRead
    rw [← hP',← hM']
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hG _)) (mul_nonneg (sq_nonneg _) (hG _))
  have hmx : Measurable (fun z : UnitInterval×(UnitInterval×UnitInterval) => (x,z)) :=
    measurable_const.prodMk measurable_id
  have hmy := (actualWeightedSlot_measurable false _ (ennEndWeight_measurable η)).comp hmx
  have hm : Measurable (actualWeightedSlot false (ennEndWeight η) x) := hmy
  unfold ennActualSquaredStep ennActualSignedStep
  change 2*ENNReal.ofReal Boundary.rate*
     ((∫⁻ z,actualWeightedSlot false (ennEndWeight η) x z ∂M)+
      (∫⁻ z,actualWeightedSlot true (ennEndWeight η) x z ∂M)) =
      ENNReal.ofReal (2*Boundary.rate*(∫ z,G z ∂M))
  rw [← lintegral_add_left hm,lintegral_congr_ae he,
    ← ofReal_integral_eq_lintegral_ofReal hGi hGn,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) Boundary.rate_pos.le),
    ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
  norm_num
  rfl

theorem ennActualSquaredStep_mono_active (G H : UnitInterval → ℝ≥0∞)
    (h : ∀ x : UnitInterval,x.val∈Ioo 0 1 → G x≤H x)
    (x : UnitInterval) (hx : x.val∈Ioo 0 1) :
    ennActualSquaredStep Boundary.prior Boundary.rate G x ≤
      ennActualSquaredStep Boundary.prior Boundary.rate H x := by
  have hc (b : Bool) :
      (∫⁻ z,actualWeightedSlot b G x z ∂slopeSiblingLaw Boundary.prior Boundary.rate) ≤
        ∫⁻ z,actualWeightedSlot b H x z ∂slopeSiblingLaw Boundary.prior Boundary.rate := by
    apply lintegral_mono_ae
    filter_upwards [actual_signs_active hx,same_actual_arms_positive] with z hz hA
    have hP := actual_slot_mobius (x:=x) (b:=z.1) hA.1 hA.2 hx.2
    cases b
    · rcases hz.1 with hY|hY
      · exact mul_le_mul' le_rfl (h _ (hP.1 ▸ hY))
      · simp [actualWeightedSlot,actualSlotSquare,physicalSignedSlot,hY]
    · rcases hz.2 with hY|hY
      · exact mul_le_mul' le_rfl (h _ (hP.2 ▸ hY))
      · simp [actualWeightedSlot,actualSlotSquare,physicalSignedSlot,hY]
  unfold ennActualSquaredStep ennActualSignedStep
  exact mul_le_mul' le_rfl (add_le_add (hc false) (hc true))

theorem enn_actual_twoEnd_certified :
    ∃ η : ℝ, 0<η ∧ ∀ x : UnitInterval,x.val∈Ioo (0:ℝ) 1 →
      ennActualSquaredStep Boundary.prior Boundary.rate (ennEndWeight η) x ≤
        (999/1000:ℝ≥0∞)*ennEndWeight η x := by
  obtain ⟨η,hη,h⟩ := actualTwoEndStep_certified
  refine ⟨η,hη,fun x hx => ?_⟩
  rw [enn_twoEnd_eq _ hη.le _ hx]
  have e := ENNReal.ofReal_le_ofReal (h x.val hx)
  rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤999/1000),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<1000),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at e

#print axioms enn_twoEnd_eq
#print axioms ennActualSquaredStep_mono_active
#print axioms enn_actual_twoEnd_certified
end Response.SATModel.ReverseReport

