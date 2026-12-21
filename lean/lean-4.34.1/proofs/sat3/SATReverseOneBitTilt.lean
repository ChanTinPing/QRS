module

public import SATReverseTiltCoupling
public import SATReverseContinuousHellinger
public import SATReverseHellingerLimit
@[expose] public section

/-! One actual continuous-bit selection in XXV (5). Keep the source
mass before comparing the normalized selected laws, so no inverse of
a rare selection enters the charge. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Filter Real
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

theorem unit_sq_le_hellinger {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    |x-y|^2≤4*bernRootSq x y := by
  have he : |x-y|^2=(√x-√y)^2*(√x+√y)^2 := by
    rw [sq_abs,show (√x-√y)^2*(√x+√y)^2=((√x)^2-(√y)^2)^2 by ring,
      Real.sq_sqrt hx.1,Real.sq_sqrt hy.1]
  rw [he]
  have ha : √x≤1 := by simpa using Real.sqrt_le_sqrt hx.2
  have hb : √y≤1 := by simpa using Real.sqrt_le_sqrt hy.2
  have hs : (√x+√y)^2≤4 := by
    have h := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add ha hb) 2
    norm_num at h
    exact h
  have h0 : (√x-√y)^2≤bernRootSq x y :=
    le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ (√x-√y)^2*4 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h0 (by norm_num)

theorem oneBitTilt_paidDisplacement {u v y z : A → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hy : Measurable y) (hz : Measurable z)
    (hU : ∀ x,u x∈Icc 0 1) (hV : ∀ x,v x∈Icc 0 1)
    (hY : ∀ x,y x∈Icc 0 1) (hZ : ∀ x,z x∈Icc 0 1)
    (hS : 0<∫ x,u x ∂μ) (hT : 0<∫ x,v x ∂μ)
    (hBit : ∀ x,(√(u x)-√(v x))^2≤bernRootSq (y x) (z x)) :
    ∃ c : Measure (A × A), IsProbabilityMeasure c ∧
      Measure.map Prod.fst c=positiveTilt (μ:=μ) (fun x => u x/(∫ p,u p ∂μ)) ∧
      Measure.map Prod.snd c=positiveTilt (μ:=μ) (fun x => v x/(∫ p,v p ∂μ)) ∧
      (∫ x,u x ∂μ)*(∫ p,|y p.1-z p.2| ∂c)^2 ≤
        10*∫ x,bernRootSq (y x) (z x) ∂μ := by
  let S := ∫ x,u x ∂μ
  let T := ∫ x,v x ∂μ
  let f := fun x => u x/S
  let g := fun x => v x/T
  let e := fun x => |y x-z x|
  let w := fun x => bernRootSq (y x) (z x)
  have hS' : 0<S := hS
  have hT' : 0<T := hT
  have hWe (x : A) : 0≤w x ∧ w x≤2 := bernRootSq_bounded (hY x) (hZ x)
  have hw : Integrable w μ := (integrable_const (2:ℝ)).mono' (by unfold w bernRootSq; fun_prop)
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hWe x).1]; exact (hWe x).2)
  have hUi : Integrable u μ := (integrable_const (1:ℝ)).mono' hu.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hU x).1]; exact (hU x).2)
  have hVi : Integrable v μ := (integrable_const (1:ℝ)).mono' hv.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hV x).1]; exact (hV x).2)
  have he (x : A) : e x∈Icc 0 1 :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [(hY x).1,(hZ x).2],by linarith only [(hY x).2,(hZ x).1]⟩⟩
  have hem : Measurable e := continuous_abs.measurable.comp (hy.sub hz)
  have hf : Measurable f := hu.div_const _
  have hg : Measurable g := hv.div_const _
  have hFi : Integrable f μ := hUi.div_const _
  have hGi : Integrable g μ := hVi.div_const _
  have hf0 (x : A) : 0≤f x := div_nonneg (hU x).1 hS'.le
  have hg0 (x : A) : 0≤g x := div_nonneg (hV x).1 hT'.le
  have hF1 : (∫ x,f x ∂μ)=1 := by simp only [f,div_eq_mul_inv,integral_mul_const]; exact mul_inv_cancel₀ hS'.ne'
  have hG1 : (∫ x,g x ∂μ)=1 := by simp only [g,div_eq_mul_inv,integral_mul_const]; exact mul_inv_cancel₀ hT'.ne'
  obtain ⟨c,hc,hL,hR,hcD⟩ := changedTilt_coupling hf hg hFi hGi hf0 hg0 hF1 hG1 hy hz hY hZ
  refine ⟨c,hc,hL,hR,?_⟩
  let N := ∫ x,u x*e x ∂μ
  let P := ∫ x,u x*(e x)^2 ∂μ
  let V := (∫ x,|f x-g x| ∂μ)/2
  let E := ∫ x,w x ∂μ
  have hcD' : (∫ p,|y p.1-z p.2| ∂c)≤N/S+V := by
    refine hcD.trans_eq ?_
    change (∫ x,f x*e x ∂μ)+V=N/S+V
    congr 1
    simp only [f,div_eq_mul_inv,N]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hAm : Measurable (fun x => √(u x)) := Real.continuous_sqrt.measurable.comp hu
  have hBm : Measurable (fun x => √(v x)) := Real.continuous_sqrt.measurable.comp hv
  have hAsq : (fun x => (√(u x))^2)=u := funext fun x => Real.sq_sqrt (hU x).1
  have hBsq : (fun x => (√(v x))^2)=v := funext fun x => Real.sq_sqrt (hV x).1
  have hTV : S*V^2≤E := by
    have he := unnormalized_hellinger_integral hAm.aestronglyMeasurable hBm.aestronglyMeasurable
      (by rw [hAsq]; exact hUi) (by rw [hBsq]; exact hVi)
      (by rw [hAsq]; exact hS) (by rw [hBsq]; exact hT)
    have hTV' : S*V^2≤∫ x,(√(u x)-√(v x))^2 ∂μ := by
      simpa only [Real.sq_sqrt (hU _).1,Real.sq_sqrt (hV _).1,V,f,g,S,T] using he
    have hs : Integrable (fun x => (√(u x)-√(v x))^2) μ := (hw.mono'
      ((hAm.sub hBm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBit x))
    exact hTV'.trans (integral_mono hs hw hBit)
  have hP0 (x : A) : u x*(e x)^2≤4*w x := by
    exact (mul_le_of_le_one_left (sq_nonneg _) (hU x).2).trans (unit_sq_le_hellinger (hY x) (hZ x))
  have hPi : Integrable (fun x => u x*(e x)^2) μ := by
    refine (hw.const_mul (4:ℝ)).mono' (hu.mul (hem.pow_const 2)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (mul_nonneg (hU x).1 (sq_nonneg _))]; exact hP0 x
  have hP : P≤4*E := by
    have h := integral_mono hPi (hw.const_mul (4:ℝ)) hP0
    rwa [integral_const_mul] at h
  have hNsq : N^2≤S*P := by
    have hs : (fun x => (√(u x)*e x)^2)=fun x => u x*(e x)^2 := by
      funext x; rw [mul_pow,Real.sq_sqrt (hU x).1]
    have h := cauchy_abs_sq_integral μ (f:=fun x => √(u x)) (g:=fun x => √(u x)*e x)
      hAm.aestronglyMeasurable (hAm.mul hem).aestronglyMeasurable
      (by rw [hAsq]; exact hUi) (by rw [hs]; exact hPi)
    have hE (x : A) : |√(u x)| * |√(u x)*e x|=u x*e x := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (he x).1),
        ← mul_assoc,← pow_two,Real.sq_sqrt (hU x).1]
    simpa only [hE,Real.sq_sqrt (hU _).1,mul_pow,N,S,P] using h
  have h1' : S*(N/S)^2≤P := by
    rw [show S*(N/S)^2=N^2/S by field_simp [hS'.ne']]
    exact (div_le_iff₀ hS').mpr (by simpa only [mul_comm] using hNsq)
  have hn (x : A × A) : 0≤|y x.1-z x.2| := abs_nonneg _
  have hcd0 : 0≤∫ p,|y p.1-z p.2| ∂c := integral_nonneg (fun p => hn p)
  change S*(∫ p,|y p.1-z p.2| ∂c)^2≤10*E
  calc
    _ ≤ S*(N/S+V)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcd0 hcD' 2) hS'.le
    _ ≤ 2*(S*(N/S)^2)+2*(S*V^2) := by
      have h := mul_nonneg hS'.le (sq_nonneg (N/S-V))
      nlinarith only [h]
    _ ≤ 2*(4*E)+2*E := add_le_add
      (mul_le_mul_of_nonneg_left (h1'.trans hP) (by norm_num))
      (mul_le_mul_of_nonneg_left hTV (by norm_num))
    _ = _ := by ring

#print axioms oneBitTilt_paidDisplacement
end Response.SATModel.ReverseReport

