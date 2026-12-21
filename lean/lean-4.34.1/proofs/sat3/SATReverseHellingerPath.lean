module

public import SATReverseOriginResponse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-! A nonsingular angular parameter for the two Bernoulli Hellinger
coordinates. The edge inverse-origin and inverse-one charges collapse
to a bounded input multiplier before summing over physical paths. -/
noncomputable section
open scoped Topology
open Filter Set MeasureTheory Real
namespace Response.SATModel.ReverseReport

def angleField (θ : ℝ) : ℝ := (Real.sin θ)^2

def angleVelocity (θ : ℝ) : ℝ := 2*Real.sin θ*Real.cos θ

def twoEndFee (η x : ℝ) : ℝ := (1-x)⁻¹+η/x

theorem angleField_hasDerivAt (θ : ℝ) : HasDerivAt angleField (angleVelocity θ) θ := by
  have h : HasDerivAt (Real.sin ^ 2) (angleVelocity θ) θ := by
    simpa [angleVelocity] using (Real.hasDerivAt_sin θ).pow 2
  change HasDerivAt (Real.sin ^ 2) (angleVelocity θ) θ
  exact h

theorem angle_input_charge (η θ : ℝ) (hθ : angleField θ ∈ Ioo 0 1) :
    (angleVelocity θ)^2*twoEndFee η (angleField θ) =
      4*(angleField θ+η*(1-angleField θ)) := by
  have hc : (Real.cos θ)^2=1-(Real.sin θ)^2 := by
    linarith only [Real.sin_sq_add_cos_sq θ]
  unfold angleField at hθ
  unfold angleVelocity twoEndFee angleField
  have h : (2*Real.sin θ*Real.cos θ)^2 = 4*(Real.sin θ)^2*(1-(Real.sin θ)^2) := by
    rw [mul_pow,mul_pow,hc]
    norm_num
  rw [h]
  let x := (Real.sin θ)^2
  change 4*x*(1-x)*((1-x)⁻¹+η/x) = _
  rw [mul_add,show 4*x*(1-x)*(1-x)⁻¹=4*x by
    rw [mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hθ.2).ne',mul_one]]
  rw [show 4*x*(1-x)*(η/x)=(4*η*(1-x))*(x*x⁻¹) by rw [div_eq_mul_inv]; ring,
    mul_inv_cancel₀ hθ.1.ne',mul_one]
  change 4*x+4*η*(1-x) = 4*(x+η*(1-x))
  ring

theorem twoEndFee_compare {η y : ℝ} (hη : 0<η) (hy : y∈Ioo 0 1) :
    ((1-y)⁻¹+y⁻¹) ≤ (max 1 η⁻¹)*twoEndFee η y := by
  let K := max 1 η⁻¹
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have h1 : (1-y)⁻¹ ≤ K*(1-y)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr (sub_pos.mpr hy.2).le) (le_max_left _ _)
  have h2 : y⁻¹ ≤ K*(η/y) := by
    calc
      _ = η⁻¹*(η/y) := by field_simp [hη.ne',hy.1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hη.le hy.1.le)
  unfold twoEndFee
  rw [mul_add]
  exact add_le_add h1 h2

theorem angle_hellinger_derivative_sq {η θ : ℝ} {F : ℝ → ℝ} {r : ℝ}
    (hη : 0<η) (hf : HasDerivAt F r (angleField θ))
    (hy : F (angleField θ) ∈ Ioo 0 1) :
    ∃ a b : ℝ,
      HasDerivAt (fun t => Real.sqrt (F (angleField t))) a θ ∧
      HasDerivAt (fun t => Real.sqrt (1-F (angleField t))) b θ ∧
      a^2+b^2 ≤ (r*angleVelocity θ)^2/4 *
        (max 1 η⁻¹)*twoEndFee η (F (angleField θ)) := by
  let y := F (angleField θ)
  let d := r*angleVelocity θ
  have hp : HasDerivAt (fun t => F (angleField t)) d θ :=
    hf.comp θ (angleField_hasDerivAt θ)
  have hp' : HasDerivAt (fun t => 1-F (angleField t)) (-d) θ :=
    hp.const_sub 1
  refine ⟨d/(2*Real.sqrt y),(-d)/(2*Real.sqrt (1-y)),?_,?_,?_⟩
  · exact hp.sqrt hy.1.ne'
  · exact hp'.sqrt (sub_pos.mpr hy.2).ne'
  · have hs : (d/(2*Real.sqrt y))^2 + ((-d)/(2*Real.sqrt (1-y)))^2 =
        d^2/4*((1-y)⁻¹+y⁻¹) := by
      have hy1 : 0≤y := hy.1.le
      have hy2 : 0≤1-y := (sub_pos.mpr hy.2).le
      have h1 : (d/(2*Real.sqrt y))^2 = d^2/4*y⁻¹ := by
        simp only [div_pow,mul_pow,Real.sq_sqrt hy1]
        simp only [show (2:ℝ)^2=4 by norm_num,div_eq_mul_inv,mul_inv_rev]
        ring
      have h2 : ((-d)/(2*Real.sqrt (1-y)))^2 = d^2/4*(1-y)⁻¹ := by
        simp only [div_pow,mul_pow,Real.sq_sqrt hy2,neg_sq]
        simp only [show (2:ℝ)^2=4 by norm_num,div_eq_mul_inv,mul_inv_rev]
        ring
      rw [h1,h2]
      ring
    rw [hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (twoEndFee_compare hη hy) (div_nonneg (sq_nonneg _) (by norm_num))

theorem interval_sq_le_length {a b : ℝ} {f : ℝ → ℝ}
    (hab : a<b) (hi : IntervalIntegrable f volume a b)
    (h2 : IntervalIntegrable (fun t => (f t)^2) volume a b) :
    (∫ t in a..b,f t)^2 ≤ (b-a)*(∫ t in a..b,(f t)^2) := by
  let μ := volume.restrict (Ioc a b)
  let _ : NeZero μ := ⟨by
    intro h
    have he := congrArg (fun ν : Measure ℝ => ν univ) h
    change (volume.restrict (Ioc a b)) univ = _ at he
    rw [Measure.restrict_apply_univ,Real.volume_Ioc] at he
    simp only [FunLike.coe_zero,Pi.zero_apply] at he
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' he⟩
  have hi' : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi
  have h2' : Integrable (fun t => (f t)^2) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp h2
  have hx := (show Even (2:ℕ) from by decide).convexOn_pow (𝕜 := ℝ)
  have h := hx.map_average_le (continuous_pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hi' h2'
  simp only [average_eq,smul_eq_mul] at h
  have hM : μ.real univ=b-a := by
    unfold μ
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [hM] at h
  rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le]
  change ((_ : ℝ) ^ 2) ≤ (b-a)*(∫ t,(f t)^2 ∂μ)
  have hP := mul_le_mul_of_nonneg_left h (sq_nonneg (b-a))
  have hW : (b-a)^2*((b-a)⁻¹*(∫ t,f t ∂μ))^2 = (∫ t,f t ∂μ)^2 := by
    field_simp [(sub_pos.mpr hab).ne']
  have hW' : (b-a)^2*((b-a)⁻¹*(∫ t,(f t)^2 ∂μ)) = (b-a)*(∫ t,(f t)^2 ∂μ) := by
    field_simp [(sub_pos.mpr hab).ne']
  simpa only [hW,hW'] using hP


def bernRootSq (x y : ℝ) : ℝ :=
  (√x-√y)^2+(√(1-x)-√(1-y))^2

theorem angle_hellinger_interval {F r : ℝ → ℝ} {η a b : ℝ}
    (hab : a<b) (hη : 0<η)
    (hf : ∀ t ∈ Icc a b,HasDerivAt F (r (angleField t)) (angleField t))
    (hy : ∀ t ∈ Icc a b,F (angleField t)∈ Ioo 0 1)
    (hr : ContinuousOn (fun t => r (angleField t)) (Icc a b)) :
    bernRootSq (F (angleField a)) (F (angleField b)) ≤
      (b-a)*(∫ t in a..b, (r (angleField t)*angleVelocity t)^2/4 *
        (max 1 η⁻¹)*twoEndFee η (F (angleField t))) := by
  let Y := fun t => F (angleField t)
  let D := fun t => r (angleField t)*angleVelocity t
  let Dp := fun t => D t/(2*√(Y t))
  let Dm := fun t => -D t/(2*√(1-Y t))
  have hY (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Y (D t) t :=
    (hf t ht).comp t (angleField_hasDerivAt t)
  have hYc : ContinuousOn Y (Icc a b) := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := hr.mul (by unfold angleVelocity; fun_prop)
  have hY' : ContinuousOn (fun t => 1-Y t) (Icc a b) := continuousOn_const.sub hYc
  have hDp : ContinuousOn Dp (Icc a b) := hDc.div (continuousOn_const.mul hYc.sqrt)
    (fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (hy t ht).1))
  have hDm : ContinuousOn Dm (Icc a b) := hDc.neg.div (continuousOn_const.mul hY'.sqrt)
    (fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (sub_pos.mpr (hy t ht).2)))
  have hiP := hDp.intervalIntegrable_of_Icc (μ:=volume) hab.le
  have hiM := hDm.intervalIntegrable_of_Icc (μ:=volume) hab.le
  have hiP2 : IntervalIntegrable (fun t => Dp t^2) volume a b := (hDp.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab.le
  have hiM2 : IntervalIntegrable (fun t => Dm t^2) volume a b := (hDm.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab.le
  have hP := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hYc.sqrt
    (fun t ht => (hY t (Ioo_subset_Icc_self ht)).sqrt (hy t (Ioo_subset_Icc_self ht)).1.ne') hiP
  have hM := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hY'.sqrt
    (fun t ht => ((hY t (Ioo_subset_Icc_self ht)).const_sub 1).sqrt
      (sub_pos.mpr (hy t (Ioo_subset_Icc_self ht)).2).ne') hiM
  have hF := hY'.inv₀ (fun t ht => (sub_pos.mpr (hy t ht).2).ne')
  have hO : ContinuousOn (fun t => η/Y t) (Icc a b) := continuousOn_const.div hYc (fun t ht => (hy t ht).1.ne')
  have hT : ContinuousOn (fun t => D t^2/4*(max 1 η⁻¹)*twoEndFee η (Y t)) (Icc a b) :=
    (((hDc.pow 2).div_const 4).mul continuousOn_const).mul (hF.add hO)
  have hiT := hT.intervalIntegrable_of_Icc (μ:=volume) hab.le
  have he (t : ℝ) (ht : t∈Icc a b) :
      Dp t^2+Dm t^2 ≤ D t^2/4*(max 1 η⁻¹)*twoEndFee η (Y t) := by
    obtain ⟨p,m,hp,hm,hpm⟩ := angle_hellinger_derivative_sq hη (hf t ht) (hy t ht)
    have ep : p=Dp t := hp.unique <| (hY t ht).sqrt (hy t ht).1.ne'
    have em : m=Dm t := hm.unique <| ((hY t ht).const_sub 1).sqrt (sub_pos.mpr (hy t ht).2).ne'
    rwa [ep,em] at hpm
  have hb := add_le_add (interval_sq_le_length hab hiP hiP2) (interval_sq_le_length hab hiM hiM2)
  change (∫ t in a..b,Dp t)=_ at hP
  change (∫ t in a..b,Dm t)=_ at hM
  rw [← mul_add,← intervalIntegral.integral_add hiP2 hiM2,hP,hM] at hb
  have hc := intervalIntegral.integral_mono_on hab.le (hiP2.add hiM2) hiT he
  have hd := hb.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab.le))
  have swapSq (x y : ℝ) : (x-y)^2=(y-x)^2 := by ring
  simpa only [bernRootSq,Y,D,swapSq (√(Y b)) (√(Y a)),
    swapSq (√(1-Y b)) (√(1-Y a))] using hd

#print axioms angle_hellinger_interval

#print axioms angle_hellinger_derivative_sq
#print axioms interval_sq_le_length
end Response.SATModel.ReverseReport

