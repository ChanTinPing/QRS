module

public import SATReverseContinuousPair
public import SATReverseMeasuredPaidKL
@[expose] public section

/-! Fixed-window comparison in XXV §5: replace the normalized
compatibility bias by the cavity law itself. The measured KL is
paid on the *whole forward record*, not only on its scalar field. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Filter InformationTheory
namespace Response.SATModel.ReverseReport

theorem meanCompatCavity_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] :
    meanCompatCavity μ (fun _ : Z=>0)=fun _=>1 := by
  funext x
  simp [meanCompatCavity,meanCompatInt,compat]

theorem paidCavity_without_reverse {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (ξ : Measure A) [IsProbabilityMeasure ξ] (μ : Measure Z) [IsProbabilityMeasure μ]
    {x : A→InteriorField} (hx : Measurable x) {y : Z→ℝ} (hy : Measurable y)
    (hy01 : ∀ᵐ z ∂μ, y z∈Icc 0 1)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) :
    let f := meanCompatCavity μ y ∘ x
    let F := ∫ a,f a ∂ξ
    let H := ∫ a,fieldInverse (x a) ∂ξ
    let W := ∫ p : A×A,(testB (x p.1) (x p.2))^8 * |(x p.1).val-(x p.2).val|^2 ∂ξ.prod ξ
    ENNReal.ofReal F * klDiv (paidPositiveTilt ξ f F) ξ ≤ ENNReal.ofReal (4*H*W) := by
  let ρ := ξ.map x
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  let f₀ := meanCompatCavity μ y
  let f := f₀ ∘ x
  let F := ∫ a,f a ∂ξ
  let H := ∫ a,fieldInverse (x a) ∂ξ
  let W₀ := fun p : InteriorField×InteriorField=>(testB p.1 p.2)^8*|p.1.val-p.2.val|^2
  let W := ∫ p : A×A,W₀ (Prod.map x x p) ∂ξ.prod ξ
  have hf : Measurable f := (meanCompatCavity_measurable μ y hy).comp hx
  have hfB (a : A) : f a ∈ Icc 1 (fieldInverse (x a)) :=
    meanCompatCavity_bounds μ y hy hy01 (x a)
  have hfI : Integrable f ξ := hH.mono' hf.aestronglyMeasurable (.of_forall fun a=>by
    rw [Real.norm_of_nonneg ((zero_le_one : (0:ℝ)≤1).trans (hfB a).1)]
    exact (hfB a).2)
  have hF : 0<F := by
    have hh := integral_mono (integrable_const 1) hfI (fun a=>(hfB a).1)
    simp at hh
    exact zero_lt_one.trans_le hh
  have hf2 : Integrable (fun a=>f a^2/(1:ℝ)) ξ := by
    apply (hH.add h8).mono' ((hf.pow_const 2).div_const (1:ℝ)).aestronglyMeasurable
    refine .of_forall fun a=>?_
    rw [div_one,Real.norm_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ ((zero_le_one : (0:ℝ)≤1).trans (hfB a).1) (hfB a).2 2
    have hx1 := (hfB a).1.trans (hfB a).2
    exact h.trans ((pow_le_pow_right₀ hx1 (by norm_num : (2:ℕ)≤8)).trans
      (le_add_of_nonneg_left (fieldInverse_nonneg (x a))))
  have h1 : paidPositiveTilt ξ (fun _=>1) 1=ξ := by
    simp [paidPositiveTilt]
  have hK := measured_paidRelativeEntropy_eq ξ hf measurable_const hfI (integrable_const 1)
    (fun a=>zero_lt_one.trans_le (hfB a).1) (fun _=>zero_lt_one) hf2 hF zero_lt_one rfl
    (by simp)
  rw [h1] at hK
  have hρH : Integrable fieldInverse ρ :=
    (integrable_map_measure fieldInverse_measurable.aestronglyMeasurable hx.aemeasurable).2 hH
  have hρ8 : Integrable (fun u=>(fieldInverse u)^8) ρ :=
    (integrable_map_measure (fieldInverse_measurable.pow_const 8).aestronglyMeasurable hx.aemeasurable).2 h8
  have hC := continuous_forward_paid_pair μ y (fun _=>0) hy measurable_const
    (hy01.mono (fun _ h=>⟨h,by simp⟩)) ρ hρH hρ8
  dsimp only at hC
  have hOne : (∫ _ : InteriorField, (1:ℝ) ∂ρ)=1 := by simp
  rw [meanCompatCavity_zero,hOne] at hC
  have hD : displacementInt μ y (fun _=>0)∈Icc 0 1 := by
    have i : Integrable y μ := (integrable_const (1:ℝ)).mono' hy.aestronglyMeasurable
      (hy01.mono fun z h=>by rw [Real.norm_of_nonneg h.1]; exact h.2)
    have e : displacementInt μ y (fun _=>0)=∫ z,y z ∂μ := by
      unfold displacementInt
      exact integral_congr_ae (hy01.mono fun _ h=>by simp only [sub_zero,abs_of_nonneg h.1])
    rw [e]
    exact ⟨integral_nonneg_of_ae (hy01.mono fun _ h=>h.1),
      (integral_mono_ae i (integrable_const 1) (hy01.mono fun _ h=>h.2)).trans_eq (by simp)⟩
  have hFM := integral_map (μ:=ξ) hx.aemeasurable (meanCompatCavity_measurable μ y hy).aestronglyMeasurable
  change (∫ a,f₀ a ∂ρ)=F at hFM
  rw [hFM] at hC
  have hPM := integral_map (μ:=ξ) hx.aemeasurable
    (show AEStronglyMeasurable (fun z=>paidRelativeDensity (f₀ z) 1 F 1) ρ by
      exact ((meanCompatCavity_measurable μ y hy).mul
        (((meanCompatCavity_measurable μ y hy).mul measurable_const).div
          measurable_const).log).aestronglyMeasurable)
  have hHM := integral_map (μ:=ξ) hx.aemeasurable fieldInverse_measurable.aestronglyMeasurable
  have hWM : (∫ p,W₀ p ∂ρ.prod ρ)=W := by
    rw [Measure.map_prod_map ξ ξ hx hx]
    apply integral_map (hx.prodMap hx).aemeasurable
    have hm : Measurable (fun p : InteriorField×InteriorField=>p.1.val-p.2.val) :=
      (measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd)
    exact ((((fieldInverse_measurable.comp measurable_fst).max
      (fieldInverse_measurable.comp measurable_snd)).pow_const 8).mul
        ((continuous_abs.measurable.comp hm).pow_const 2)).aestronglyMeasurable
  change (∫ a,paidRelativeDensity (f₀ a) 1 F 1 ∂ρ)=
    ∫ a,paidRelativeDensity (f a) 1 F 1 ∂ξ at hPM
  change (∫ a,fieldInverse a ∂ρ)=H at hHM
  rw [hPM,hHM,hWM] at hC
  have hHw : 0≤H := integral_nonneg fun a=>fieldInverse_nonneg (x a)
  have hW : 0≤W := integral_nonneg fun p=>mul_nonneg
    (pow_nonneg ((fieldInverse_nonneg (x p.1)).trans (le_max_left _ _)) _) (sq_nonneg _)
  change ENNReal.ofReal F * klDiv (paidPositiveTilt ξ f F) ξ ≤ ENNReal.ofReal (4*H*W)
  rw [hK]
  apply ENNReal.ofReal_le_ofReal
  exact hC.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hD.1 hD.2))

#print axioms paidCavity_without_reverse
end Response.SATModel.ReverseReport

