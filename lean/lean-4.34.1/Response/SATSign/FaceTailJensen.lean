module

public import Response.SATSign.FaceTailPoint
public import Mathlib.Analysis.Convex.Integral
@[expose] public section

namespace Response.SATSign
open Set MeasureTheory

theorem tailJensenBound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : z∈Icc (0:ℝ) 1)
    (f : α→ℝ) (s : ℕ) (hf : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1)
    (hfi : Integrable f μ) (hgi : Integrable (fun i=>tailPerspective (s+1) v (f i)) μ)
    (hmean : (∫ i,f i ∂μ)=z) :
    let Δ := (∫ i,tailPerspective (s+1) v (f i) ∂μ)-tailPerspective (s+1) v z
    0≤Δ ∧ Δ≤(1-z)*(1-(tailRatio v z)^s) := by
  have H := (tailPerspective_convex (s+1) hv hv').map_integral_le
    (tailPerspective_continuous (s+1) hv hv') isClosed_Icc hf hfi hgi
  rw [hmean] at H
  have HI : (∫ i,tailPerspective (s+1) v (f i) ∂μ)≤∫ i,1-f i ∂μ := by
    refine integral_mono_ae hgi ((integrable_const _).sub hfi) ?_
    filter_upwards [hf] with i hi
    exact (tailPerspective_range s hv hv' hi).2
  rw [integral_sub (integrable_const _) hfi,integral_const,hmean] at HI
  simp only [probReal_univ, one_smul] at HI
  refine ⟨sub_nonneg.2 H,?_⟩
  rw [tailPerspective_succ s hv hv' hz]
  linarith only [HI,show (1-z)*(1-(tailRatio v z)^s)=1-z-(1-z)*(tailRatio v z)^s by ring]

noncomputable def negativeTailPay (s t : ℕ) (v z Δ : ℝ) : ℝ :=
  v^(s+1+t)*((tailRatio v z)^t/(1-v*z))*Δ

theorem negativeTailPay_pointwise {v z Δ : ℝ} (hv : 0≤v) (hv' : v<1)
    (hz : z∈Icc (0:ℝ) 1) (hz' : z<1) (s t : ℕ)
    (hΔ : 0≤Δ) (hΔ' : Δ≤(1-z)*(1-(tailRatio v z)^s)) :
    let Q := negativeTailPay s t v z Δ
    0≤Q ∧ Q≤v^(s+1+t) ∧ Q≤(s:ℝ)*(v^(s+1+t)*(1-v))*(z/(1-z)) ∧
      Q≤(s:ℝ)*v^(s+1+t)/((2718/1000:ℝ)*((t:ℝ)+1)) := by
  let x := tailRatio v z
  let v0 := v^(s+1+t)
  have hv0 : 0≤v0 := by unfold v0; positivity
  have hx := tailRatio_unit hv hv' hz
  have hx0 : 0≤x := hx.1
  have hz0 : 0≤z := hz.1
  have hd := tailDen_pos hv hv' hz
  have hpos : 0≤v0*(x^t/(1-v*z)) := by positivity
  have hOne : 0≤1-x^s := sub_nonneg.2 (pow_le_one₀ hx.1 hx.2)
  have hMain := mul_le_mul_of_nonneg_left hΔ' hpos
  have hxFormula : x=(1-z)/(1-v*z) := rfl
  have hM : v0*(x^t/(1-v*z))*((1-z)*(1-x^s))=v0*(x^(t+1)*(1-x^s)) := by
    rw [pow_succ,hxFormula]
    field_simp [hd.ne']
    <;> ring
  rw [hM] at hMain
  have hn : negativeTailPay s t v z Δ≤v0*(x^(t+1)*(1-x^s)) := hMain
  refine ⟨mul_nonneg hpos hΔ,?_,?_,?_⟩
  · have H := (mul_le_of_le_one_left hOne (pow_le_one₀ hx.1 hx.2 : x^(t+1)≤1)).trans
      (sub_le_self 1 (pow_nonneg hx0 s))
    exact hn.trans (mul_le_of_le_one_right hv0 H)
  · have hh := one_sub_pow_le_nat x s hx.1 hx.2
    have hR : 1-x≤(1-v)*z/(1-z) := by
      have h1 : 1-x=(1-v)*z/(1-v*z) := by
        rw [hxFormula]
        apply (eq_div_iff hd.ne').2
        rw [sub_mul,div_mul_cancel₀ _ hd.ne']
        ring
      rw [h1]
      apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hz')
      exact sub_le_sub_left (mul_le_of_le_one_left hz.1 hv'.le) _
    have H := mul_le_mul_of_nonneg_left hR (show 0≤(s:ℝ) by positivity)
    have hh' := mul_le_of_le_one_left hOne (pow_le_one₀ hx.1 hx.2 : x^(t+1)≤1)
    have h := (mul_le_mul_of_nonneg_left (hh'.trans (hh.trans H)) hv0)
    exact hn.trans (h.trans (by unfold v0; ring_nf; rfl))
  · have hh := one_sub_pow_le_nat x s hx.1 hx.2
    have h := mul_le_mul_of_nonneg_left hh (pow_nonneg hx.1 (t+1))
    have hP := mul_le_mul_of_nonneg_left (tailPower_price x t hx.1 hx.2) (show 0≤(s:ℝ) by positivity)
    have H : x^(t+1)*(1-x^s)≤(s:ℝ)*(1/((2718/1000:ℝ)*((t:ℝ)+1))) := by
      nlinarith only [h,hP]
    exact hn.trans ((mul_le_mul_of_nonneg_left H hv0).trans (by unfold v0; ring_nf; rfl))

end Response.SATSign
