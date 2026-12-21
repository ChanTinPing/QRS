module

public import SATReverseIntegralCauchy
@[expose] public section

/-! Continuous form of the one-sided paid Hellinger inequality. The two
laws use their own exact normalization, with no common lower bound. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem integral_square_offset {f g : A → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hF : Integrable (fun z => (f z)^2) μ) (hG : Integrable (fun z => (g z)^2) μ)
    (t : ℝ) (ht : t^2=1) :
    Integrable (fun z => (f z+t*g z)^2) μ ∧
      (∫ z,(f z+t*g z)^2 ∂μ) =
        (∫ z,(f z)^2 ∂μ)+(∫ z,(g z)^2 ∂μ)+(2*t)*(∫ z,f z*g z ∂μ) := by
  have hp := (product_integrable_of_integrable_squares μ hf hg hF hG).const_mul (2*t)
  have he : (fun z => (f z+t*g z)^2)=fun z => (f z)^2+(g z)^2+(2*t)*(f z*g z) := by
    funext z
    rw [add_sq,mul_pow,ht,one_mul]
    ring
  rw [he]
  have hFG : Integrable (fun z => (f z)^2+(g z)^2) μ := hF.add hG
  exact ⟨hFG.add hp,by rw [integral_add hFG hp,integral_add hF hG,integral_const_mul]⟩

theorem dot_abs_normalized_integral {u v : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hU : Integrable (fun z => (u z)^2) μ) (hV : Integrable (fun z => (v z)^2) μ)
    (hU1 : (∫ z,(u z)^2 ∂μ)=1) (hV1 : (∫ z,(v z)^2 ∂μ)=1) :
    ((∫ a, |(u a)^2 - (v a)^2| ∂μ)/2)^2 ≤ 1 - (∫ a, u a * v a ∂μ)^2 := by
  have hm := integral_square_offset hu hv hU hV (-1) (by norm_num)
  have hp := integral_square_offset hu hv hU hV 1 (by norm_num)
  simp only [one_mul,neg_mul] at hm hp
  simp only [← sub_eq_add_neg] at hm
  have hc := cauchy_abs_sq_integral μ (hu.sub hv) (hu.add hv) hm.1 hp.1
  have he : (∫ a,|u a-v a| * |u a+v a| ∂μ)=(∫ a,|(u a)^2-(v a)^2| ∂μ) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun a => ?_
    change |u a-v a| * |u a+v a| = |(u a)^2-(v a)^2|
    rw [← abs_mul]
    congr 1
    ring
  simp only [Pi.sub_apply,Pi.add_apply] at hc
  rw [he,hm.2,hp.2,hU1,hV1] at hc
  nlinarith only [hc]

theorem unnormalized_hellinger_integral {a b : A → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hA : Integrable (fun x => (a x)^2) μ) (hB : Integrable (fun x => (b x)^2) μ)
    (hS : 0 < ∫ x,(a x)^2 ∂μ) (hT : 0 < ∫ x,(b x)^2 ∂μ) :
    (∫ x,(a x)^2 ∂μ) *
        ((∫ x, |(a x)^2/(∫ z,(a z)^2 ∂μ) - (b x)^2/(∫ z,(b z)^2 ∂μ)| ∂μ)/2)^2 ≤
      ∫ x,(a x-b x)^2 ∂μ := by
  let S := ∫ x,(a x)^2 ∂μ
  let T := ∫ x,(b x)^2 ∂μ
  let C := ∫ x,a x*b x ∂μ
  change 0<S at hS
  change 0<T at hT
  let u : A → ℝ := fun x => a x/√S
  let v : A → ℝ := fun x => b x/√T
  have hU (x : A) : (u x)^2=(a x)^2/S := by
    dsimp [u]; rw [div_pow,Real.sq_sqrt hS.le]
  have hV (x : A) : (v x)^2=(b x)^2/T := by
    dsimp [v]; rw [div_pow,Real.sq_sqrt hT.le]
  have hu : AEStronglyMeasurable u μ := (ha.aemeasurable.div aemeasurable_const).aestronglyMeasurable
  have hv : AEStronglyMeasurable v μ := (hb.aemeasurable.div aemeasurable_const).aestronglyMeasurable
  have hu2 : Integrable (fun x => (u x)^2) μ := by
    simp only [hU,div_eq_mul_inv]
    exact hA.mul_const _
  have hv2 : Integrable (fun x => (v x)^2) μ := by
    simp only [hV,div_eq_mul_inv]
    exact hB.mul_const _
  have hU1 : (∫ x,(u x)^2 ∂μ)=1 := by
    simp only [hU,div_eq_mul_inv,integral_mul_const]
    exact mul_inv_cancel₀ hS.ne'
  have hV1 : (∫ x,(v x)^2 ∂μ)=1 := by
    simp only [hV,div_eq_mul_inv,integral_mul_const]
    exact mul_inv_cancel₀ hT.ne'
  have hUVC : (∫ x,u x*v x ∂μ)=C/(√S*√T) := by
    calc
      _ = ∫ x,(a x*b x)/(√S*√T) ∂μ := integral_congr_ae
        (Eventually.of_forall fun x => div_mul_div_comm _ _ _ _)
      _ = _ := by simp only [C,div_eq_mul_inv,integral_mul_const]
  have hDs : (∫ x,u x*v x ∂μ)^2=C^2/(S*T) := by
    rw [hUVC,div_pow,mul_pow,Real.sq_sqrt hS.le,Real.sq_sqrt hT.le]
  have h := dot_abs_normalized_integral hu hv hu2 hv2 hU1 hV1
  simp only [hU,hV,hDs] at h
  have hs := (integral_square_offset ha hb hA hB (-1) (by norm_num)).2
  have hRaw : (∫ x,(a x-b x)^2 ∂μ)=S+T-2*C := by
    simp only [neg_mul,one_mul,← sub_eq_add_neg] at hs
    rw [hs]
    change S+T+2*(-1)*C=S+T-2*C
    ring
  change S*((∫ x,|(a x)^2/S-(b x)^2/T| ∂μ)/2)^2≤_
  rw [hRaw]
  calc
    _ ≤ S*(1-C^2/(S*T)) := mul_le_mul_of_nonneg_left h hS.le
    _ = S-C^2/T := by field_simp [hS.ne',hT.ne']
    _ ≤ S+T-2*C := by
      have he : (S+T-2*C)-(S-C^2/T)=(T-C)^2/T := by field_simp [hT.ne']; ring
      have h0 : 0≤(S+T-2*C)-(S-C^2/T) := by rw [he]; exact div_nonneg (sq_nonneg _) hT.le
      exact sub_nonneg.mp h0

#print axioms unnormalized_hellinger_integral
end Response.SATModel.ReverseReport

