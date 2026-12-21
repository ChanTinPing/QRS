module

public import Response.SATSign.FaceSeriesExpect
@[expose] public section

namespace Response.SATSign
open Set MeasureTheory

theorem rowMomentTensor_summable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (f g : α→ℝ) (a b : ℕ→ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1) (hG : ∀ᵐ i ∂μ,g i∈Icc (0:ℝ) 1)
    (ha : Summable (fun n=>|a n|)) (hb : Summable (fun n=>|b n|)) :
    Summable (fun p : ℕ×ℕ=>a p.1*b p.2*(∫ i,(f i)^p.1*(g i)^p.2 ∂μ)) := by
  have H := ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>?_ ) H
  have hB : ∀ᵐ i ∂μ,0≤(f i)^p.1*(g i)^p.2 ∧ (f i)^p.1*(g i)^p.2≤1 := by
    filter_upwards [hF,hG] with i hi hj
    have h1 := pow_nonneg hi.1 p.1
    have h2 := pow_nonneg hj.1 p.2
    have h3 := pow_le_one₀ hi.1 hi.2 (n:=p.1)
    have h4 := pow_le_one₀ hj.1 hj.2 (n:=p.2)
    exact ⟨mul_nonneg h1 h2, (mul_le_of_le_one_right h1 h4).trans h3⟩
  have hi : Integrable (fun i=>(f i)^p.1*(g i)^p.2) μ := by
    refine (integrable_const 1).mono' (by fun_prop) ?_
    filter_upwards [hB] with i hi
    simpa only [Real.norm_eq_abs,abs_of_nonneg hi.1] using hi.2
  have hl := integral_nonneg_of_ae (hB.mono fun _ h=>h.1)
  have hU : (∫ i,(f i)^p.1*(g i)^p.2 ∂μ)≤1 := by
    have h := integral_mono_ae hi (integrable_const 1) (hB.mono fun _ h=>h.2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hU

/-- Identity of the signed recurrence row with the conditional Jensen gap,
at a fixed pair of scalar reads (V,z). The two powers are ordinary
moment reads, not a formal pointwise selection of posteriors. -/
theorem conditionalNegativeKernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (f : α→ℝ) (s t : ℕ) {v z : ℝ}
    (hv : 0≤v) (hv' : v<1) (hz : z∈Icc (0:ℝ) 1)
    (hf : Measurable f) (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1) :
    let P := realCoeffLayers v (-v) v (realInitialCoeffInner v) (s+1)
    let Q := realCoeffLayers v (-v) v (fun j=>v^j) t
    let Δ := (∫ i,tailPerspective (s+1) v (f i) ∂μ)-tailPerspective (s+1) v z
    (∑' p : ℕ×ℕ,P p.1*Q p.2*((∫ i,(f i)^p.1*z^p.2 ∂μ)-z^(p.1+p.2))) =
      negativeTailPay s t v z Δ := by
  let P := realCoeffLayers v (-v) v (realInitialCoeffInner v) (s+1)
  let Q := realCoeffLayers v (-v) v (fun j=>v^j) t
  let G := fun i : α=>z
  have hG : ∀ᵐ i ∂μ,G i∈Icc (0:ℝ) 1 := Filter.Eventually.of_forall fun _=>hz
  obtain ⟨hP,hQ,hPz,hQz⟩ := rowEval_negative v z (s+1) t hv hv' hz.1 hz.2
  have hX := rowEval_integral_mat f G P Q hf measurable_const hF hG hP hQ
  have hY := rowEval_integral_mat G G P Q measurable_const measurable_const hG hG hP hQ
  have hA := rowMomentTensor_summable (μ:=μ) f G P Q hf measurable_const hF hG hP hQ
  have hB := rowMomentTensor_summable (μ:=μ) G G P Q measurable_const measurable_const hG hG hP hQ
  have hzPow (p : ℕ×ℕ) :
      z^(p.1+p.2)=(∫ i,G i^p.1*G i^p.2 ∂μ) := by
    simp [G,pow_add]
  have hC (p : ℕ×ℕ) :
      P p.1*Q p.2*((∫ i,(f i)^p.1*z^p.2 ∂μ)-z^(p.1+p.2))=
      P p.1*Q p.2*(∫ i,(f i)^p.1*G i^p.2 ∂μ)-
      P p.1*Q p.2*(∫ i,G i^p.1*G i^p.2 ∂μ) := by
    rw [hzPow,mul_sub]
  change (∑' p : ℕ×ℕ,P p.1*Q p.2*((∫ i,(f i)^p.1*z^p.2 ∂μ)-z^(p.1+p.2))) = _
  simp_rw [hC]
  rw [hA.tsum_sub hB,← hX,← hY]
  have hPf : ∀ᵐ i ∂μ,rowEval (f i) P=v^(s+1)*tailPerspective (s+1) v (f i) := by
    filter_upwards [hF] with i hi
    have H := (rowEval_negative v (f i) (s+1) t hv hv' hi.1 hi.2).2.2.1
    change rowEval (f i) P=_
    rw [H,mul_pow,tailPerspective]
    ring
  have hPz' : rowEval z P=v^(s+1)*tailPerspective (s+1) v z := by
    rw [hPz,mul_pow,tailPerspective]
    ring
  have hX' : (∫ i,rowEval (f i) P*rowEval (G i) Q ∂μ)=
       v^(s+1)*(∫ i,tailPerspective (s+1) v (f i) ∂μ)*rowEval z Q := by
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hPf] with i hi
    rw [hi]
  have hY' : (∫ i,rowEval (G i) P*rowEval (G i) Q ∂μ)=
      v^(s+1)*tailPerspective (s+1) v z*rowEval z Q := by
    simp only [G,integral_const,probReal_univ,one_smul,hPz']
  rw [hX',hY',hQz,negativeTailPay,pow_add,mul_pow]
  ring

/-- Mean calibration of the two independent posterior reports is enough:
their product is calibrated to the product of their two prior reads. -/
theorem conditionalNegativeKernel_pair
    (A B : Response.ER.Law)
    {v x y : ℝ} (hv : 0≤v) (hv' : v<1)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hxy : x*y<1)
    (ha : Response.SATModel.moment A 1=x) (hb : Response.SATModel.moment B 1=y)
    (s t : ℕ) :
    let μ := Response.SAT.independent A B
    let f := fun p : Response.ER.UnitInterval × Response.ER.UnitInterval=>p.1.val*p.2.val
    let z := x*y
    let P := realCoeffLayers v (-v) v (realInitialCoeffInner v) (s+1)
    let Q := realCoeffLayers v (-v) v (fun j=>v^j) t
    let T := ∑' p : ℕ×ℕ,P p.1*Q p.2*((∫ i,(f i)^p.1*z^p.2 ∂μ)-z^(p.1+p.2))
    0≤T ∧ T≤v^(s+1+t) ∧ T≤(s:ℝ)*(v^(s+1+t)*(1-v))*(z/(1-z)) ∧
      T≤(s:ℝ)*v^(s+1+t)/((2718/1000:ℝ)*((t:ℝ)+1)) := by
  let μ := Response.SAT.independent A B
  let f := fun p : Response.ER.UnitInterval × Response.ER.UnitInterval=>p.1.val*p.2.val
  let z := x*y
  have hz : z∈Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have hf : Measurable f := by unfold f; fun_prop
  have hFa (p : Response.ER.UnitInterval × Response.ER.UnitInterval) : f p∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg p.1.property.1 p.2.property.1,
      (mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans p.1.property.2⟩
  have hF : ∀ᵐ p ∂μ,f p∈Icc (0:ℝ) 1 := Filter.Eventually.of_forall hFa
  have hFI : Integrable f μ := by
    refine (integrable_const 1).mono' hf.aestronglyMeasurable ?_
    exact hF.mono (fun i hi=>by rw [Real.norm_eq_abs,abs_of_nonneg hi.1]; exact hi.2)
  have hGI : Integrable (fun i=>tailPerspective (s+1) v (f i)) μ := by
    refine (integrable_const 1).mono' (by unfold tailPerspective tailRatio f; fun_prop) ?_
    filter_upwards [hF] with i hi
    have h := tailPerspective_range s hv hv' hi
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2.trans (sub_le_self 1 hi.1)
  have hmean : (∫ i,f i ∂μ)=z := by
    unfold μ Response.SAT.independent f
    rw [integral_prod_mul]
    have he (C : Response.ER.Law) : (∫ i,i.val ∂C.toMeasure)=Response.SATModel.moment C 1 := by
      simp [Response.SATModel.moment]
    rw [he A,he B,ha,hb]
  have h := tailJensenBound (μ:=μ) hv hv' hz f s hF hFI hGI hmean
  let P := realCoeffLayers v (-v) v (realInitialCoeffInner v) (s+1)
  let Q := realCoeffLayers v (-v) v (fun j=>v^j) t
  let T := ∑' p : ℕ×ℕ,P p.1*Q p.2*((∫ i,(f i)^p.1*z^p.2 ∂μ)-z^(p.1+p.2))
  have hT : T=negativeTailPay s t v z
      ((∫ i,tailPerspective (s+1) v (f i) ∂μ)-tailPerspective (s+1) v z) :=
    conditionalNegativeKernel (μ:=μ) f s t hv hv' hz hf hF
  change 0≤T ∧ T≤v^(s+1+t) ∧ T≤(s:ℝ)*(v^(s+1+t)*(1-v))*(z/(1-z)) ∧
      T≤(s:ℝ)*v^(s+1+t)/((2718/1000:ℝ)*((t:ℝ)+1))
  rw [hT]
  exact negativeTailPay_pointwise hv hv' hz hxy s t h.1 h.2

end Response.SATSign

