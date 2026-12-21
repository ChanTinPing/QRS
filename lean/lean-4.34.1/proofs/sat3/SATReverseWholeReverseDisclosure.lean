module

public import SATReverseOneBitForward
public import SATReverseWholeRecordCavity
@[expose] public section

/-! XXV(5)--(6) together on the whole forward record. The
reverse bare branch is replaced in one common-sample coupling;
its old bit mass, and its actual forward normalizer, both pay
the KL. The projected scalar is only the likelihood, not the
space on which the entropy is charged. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter InformationTheory
namespace Response.SATModel.ReverseReport

theorem reciprocalLikelihood_real_bounds {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (ξ : Measure A) (μ : Measure Z) [IsProbabilityMeasure μ] {x : A→InteriorField} (hx : Measurable x)
    {y : Z→ℝ} (hy : Measurable y) (hY : ∀ᵐ z ∂μ,y z∈Icc 0 1)
    (hI : Integrable (fieldInverse ∘ x) ξ) :
    let f := meanCompatCavity μ y ∘ x
    Measurable f ∧ Integrable f ξ ∧ ∀ a,f a∈Icc 1 (fieldInverse (x a)) := by
  let f := meanCompatCavity μ y ∘ x
  have hf : Measurable f := (meanCompatCavity_measurable μ y hy).comp hx
  have hb (a : A) : f a∈Icc 1 (fieldInverse (x a)) :=
    meanCompatCavity_bounds μ y hy hY (x a)
  exact ⟨hf,hI.mono' hf.aestronglyMeasurable (.of_forall fun a=>by
    rw [Real.norm_of_nonneg (zero_le_one.trans (hb a).1)]; exact (hb a).2),hb⟩

theorem paidCavity_reverse_disclosure {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (ξ : Measure A) [IsProbabilityMeasure ξ] (μ : Measure Z) [IsProbabilityMeasure μ]
    {x : A→InteriorField} (hx : Measurable x)
    {u v y z : Z→ℝ} (hu : Measurable u) (hv : Measurable v) (hy : Measurable y) (hz : Measurable z)
    (hU : ∀ t,u t∈Icc 0 1) (hV : ∀ t,v t∈Icc 0 1)
    (hY : ∀ t,y t∈Icc 0 1) (hZ : ∀ t,z t∈Icc 0 1)
    (hS : 0<∫ t,u t ∂μ) (hT : 0<∫ t,v t ∂μ)
    (hBit : ∀ t,(Real.sqrt (u t)-Real.sqrt (v t))^2≤bernRootSq (y t) (z t))
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) :
    let S := ∫ t,u t ∂μ
    let T := ∫ t,v t ∂μ
    let f := meanCompatCavity (positiveTilt (μ:=μ) (fun t=>u t/S)) y ∘ x
    let g := meanCompatCavity (positiveTilt (μ:=μ) (fun t=>v t/T)) z ∘ x
    let F := ∫ a,f a ∂ξ
    let G := ∫ a,g a ∂ξ
    let H := ∫ a,fieldInverse (x a) ∂ξ
    let W := ∫ p : A×A,(testB (x p.1) (x p.2))^8*|(x p.1).val-(x p.2).val|^2 ∂ξ.prod ξ
    ENNReal.ofReal S * (ENNReal.ofReal F*klDiv (paidPositiveTilt ξ f F) (paidPositiveTilt ξ g G)) ≤
      ENNReal.ofReal (40*H*W*(∫ t,bernRootSq (y t) (z t) ∂μ)) := by
  let S := ∫ t,u t ∂μ
  let T := ∫ t,v t ∂μ
  let M := positiveTilt (μ:=μ) (fun t=>u t/S)
  let N := positiveTilt (μ:=μ) (fun t=>v t/T)
  let ρ := ξ.map x
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have huI : Integrable u μ := (integrable_const (1:ℝ)).mono' hu.aestronglyMeasurable
    (.of_forall fun t=>by rw [Real.norm_of_nonneg (hU t).1]; exact (hU t).2)
  have hvI : Integrable v μ := (integrable_const (1:ℝ)).mono' hv.aestronglyMeasurable
    (.of_forall fun t=>by rw [Real.norm_of_nonneg (hV t).1]; exact (hV t).2)
  let _ : IsProbabilityMeasure M :=
    paidPositiveTilt_probability μ huI (.of_forall fun t=>(hU t).1) hS rfl
  let _ : IsProbabilityMeasure N :=
    paidPositiveTilt_probability μ hvI (.of_forall fun t=>(hV t).1) hT rfl
  let f₀ := meanCompatCavity M y
  let g₀ := meanCompatCavity N z
  let f := f₀ ∘ x
  let g := g₀ ∘ x
  let F := ∫ a,f a ∂ξ
  let G := ∫ a,g a ∂ξ
  let H := ∫ a,fieldInverse (x a) ∂ξ
  let W₀ := fun p : InteriorField×InteriorField=>(testB p.1 p.2)^8*|p.1.val-p.2.val|^2
  let W := ∫ p : A×A,W₀ (Prod.map x x p) ∂ξ.prod ξ
  obtain ⟨hf,hfI,hfB⟩ := reciprocalLikelihood_real_bounds ξ M hx hy (.of_forall hY) hH
  obtain ⟨hg,hgI,hgB⟩ := reciprocalLikelihood_real_bounds ξ N hx hz (.of_forall hZ) hH
  change Measurable f at hf
  change Measurable g at hg
  have hPositive {k : A→ℝ} (hk : Integrable k ξ) (hB : ∀ a,1≤k a) : 0<∫ a,k a ∂ξ := by
    have h := integral_mono (integrable_const 1) hk hB
    simp at h
    exact zero_lt_one.trans_le h
  have hF : 0<F := hPositive hfI (fun a=>(hfB a).1)
  have hG : 0<G := hPositive hgI (fun a=>(hgB a).1)
  have hf2 : Integrable (fun a=>f a^2/g a) ξ := by
    apply (hH.add h8).mono' ((hf.pow_const 2).div hg).aestronglyMeasurable
    refine .of_forall fun a=>?_
    change ‖f a^2/g a‖ ≤ fieldInverse (x a)+(fieldInverse (x a))^8
    have hg1 : 1≤g a := (hgB a).1
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans hg1))]
    have hA := (div_le_self (sq_nonneg (f a)) hg1)
    have hB := pow_le_pow_left₀ ((zero_le_one : (0:ℝ)≤1).trans (hfB a).1) (hfB a).2 2
    have hx1 := (hfB a).1.trans (hfB a).2
    exact hA.trans (hB.trans ((pow_le_pow_right₀ hx1 (by norm_num : (2:ℕ)≤8)).trans
      (le_add_of_nonneg_left (fieldInverse_nonneg (x a)))))
  have hK := measured_paidRelativeEntropy_eq ξ hf hg hfI hgI
    (fun a=>zero_lt_one.trans_le (hfB a).1) (fun a=>zero_lt_one.trans_le (hgB a).1)
    hf2 hF hG rfl rfl
  have hρH : Integrable fieldInverse ρ :=
    (integrable_map_measure fieldInverse_measurable.aestronglyMeasurable hx.aemeasurable).2 hH
  have hρ8 : Integrable (fun u=>(fieldInverse u)^8) ρ :=
    (integrable_map_measure (fieldInverse_measurable.pow_const 8).aestronglyMeasurable hx.aemeasurable).2 h8
  have hC := continuous_forward_oneBit hu hv hy hz hU hV hY hZ hS hT hBit ρ hρH hρ8
  change S*(∫ a,paidRelativeDensity (f₀ a) (g₀ a) (∫ a,f₀ a ∂ρ) (∫ a,g₀ a ∂ρ) ∂ρ)≤
    40*(∫ a,fieldInverse a ∂ρ)*(∫ p,W₀ p ∂ρ.prod ρ)*(∫ t,bernRootSq (y t) (z t) ∂μ) at hC
  have hfM := meanCompatCavity_measurable M y hy
  have hgM := meanCompatCavity_measurable N z hz
  have hFM : (∫ a,f₀ a ∂ρ)=F := integral_map hx.aemeasurable hfM.aestronglyMeasurable
  have hGM : (∫ a,g₀ a ∂ρ)=G := integral_map hx.aemeasurable hgM.aestronglyMeasurable
  have hHM : (∫ a,fieldInverse a ∂ρ)=H :=
    integral_map hx.aemeasurable fieldInverse_measurable.aestronglyMeasurable
  have hMeas : Measurable (fun a=>paidRelativeDensity (f₀ a) (g₀ a) F G) :=
    hfM.mul (((hfM.mul measurable_const).div (hgM.mul measurable_const)).log)
  have hPM : (∫ a,paidRelativeDensity (f₀ a) (g₀ a) F G ∂ρ)=
      ∫ a,paidRelativeDensity (f a) (g a) F G ∂ξ :=
    integral_map hx.aemeasurable hMeas.aestronglyMeasurable
  have hWM : (∫ p,W₀ p ∂ρ.prod ρ)=W := by
    rw [Measure.map_prod_map ξ ξ hx hx]
    apply integral_map (hx.prodMap hx).aemeasurable
    have hm : Measurable (fun p : InteriorField×InteriorField=>p.1.val-p.2.val) :=
      (measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd)
    exact ((((fieldInverse_measurable.comp measurable_fst).max
      (fieldInverse_measurable.comp measurable_snd)).pow_const 8).mul
        ((continuous_abs.measurable.comp hm).pow_const 2)).aestronglyMeasurable
  rw [hFM,hGM,hPM,hHM,hWM] at hC
  change ENNReal.ofReal S * (ENNReal.ofReal F * klDiv (paidPositiveTilt ξ f F) (paidPositiveTilt ξ g G)) ≤ _
  rw [hK,← ENNReal.ofReal_mul hS.le]
  exact ENNReal.ofReal_le_ofReal hC

#print axioms paidCavity_reverse_disclosure
end Response.SATModel.ReverseReport

