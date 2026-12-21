module

public import Response.SAT.GRooted
public import Response.SAT.GLayer
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval Law)
open Reflection (hit)

def dust (x : Input) := (√x.2.val - x.2.val)/√x.1.val
def kappa (d : ℝ) (ν : ChannelLaw) :=
  2*d*(∫ x, dust x ∂(hit ν ν).toMeasure)
def bits (M : ChannelLaw) : Scalar := (byWeight M.toMeasure dust).map Prod.fst

theorem dust_meas : Measurable dust := by unfold dust; fun_prop

theorem root_gap (x : UnitInterval) : 0 ≤ √x.val - x.val := by
  nlinarith only [sqrt_nonneg x.val,sq_sqrt x.property.1,
    sqrt_le_one.mpr x.property.2,
    mul_le_of_le_one_left (sqrt_nonneg x.val) (sqrt_le_one.mpr x.property.2)]

theorem dust_nn (x : Input) : 0 ≤ dust x :=
  div_nonneg (root_gap x.2) (sqrt_nonneg _)

variable {M : ChannelLaw} {ρ : Law} {ν : ChannelLaw}

theorem dust_int (h : SafeArm M) : Integrable dust M.toMeasure := by
  apply h.2.mono' dust_meas.aestronglyMeasurable
  filter_upwards [h.1] with x hx
  rw [Real.norm_of_nonneg (dust_nn _),dust,reciprocal,← one_div]
  exact div_le_div₀ zero_le_one
    ((sub_le_self _ x.2.property.1).trans (sqrt_le_one.mpr x.2.property.2))
    hx (sub_nonneg.mp (root_gap x.1))

theorem bits_fin (h : SafeArm M) : IsFiniteMeasure (bits M) := by
  have : IsFiniteMeasure (byWeight M.toMeasure dust) :=
    isFiniteMeasure_withDensity_ofReal (dust_int h).2
  unfold bits
  infer_instance

theorem bits_live (h : SafeArm M) : LiveAt (bits M) := by
  apply (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)).mpr
  exact Filter.Eventually.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _)) h.1

theorem bits_mass (M : ChannelLaw) :
    (bits M).real Set.univ = ∫ x, dust x ∂M.toMeasure := by
  have he := weighted M.toMeasure dust_meas dust_nn (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at he
  rw [bits,measureReal_def,Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ]
  exact he

theorem bits_rad (h : SafeArm M) (n : ℕ) :
    (∫ x, rad n x ∂bits M) = rooted M n - mixed M 1 n := by
  rw [bits,integral_map measurable_fst.aemeasurable (show Continuous (rad n) by
    unfold rad; fun_prop).aestronglyMeasurable,weighted _ dust_meas dust_nn,
    rooted,mixed,← integral_sub (compact_int (tip_cont _)) (compact_int (mono_cont _ _))]
  apply integral_congr_ae
  filter_upwards [h.1] with x hx
  unfold rad dust tip mono
  rw [pow_one]
  field_simp
end Response.SAT.Frame