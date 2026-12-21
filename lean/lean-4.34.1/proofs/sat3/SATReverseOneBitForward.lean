module

public import SATReverseOneBitTilt
public import SATReverseContinuousPair
public import SATReverseHellingerLimit
@[expose] public section

/-! True tilted compatibility at a fixed reverse bit. The actual tilt
marginals are recovered from a single common-sample coupling; the
forward law is never replaced or reweighted in the pair test. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Filter Real
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

theorem continuous_forward_oneBit {u v y z : A → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hy : Measurable y) (hz : Measurable z)
    (hU : ∀ x,u x∈Icc 0 1) (hV : ∀ x,v x∈Icc 0 1)
    (hY : ∀ x,y x∈Icc 0 1) (hZ : ∀ x,z x∈Icc 0 1)
    (hS : 0<∫ x,u x ∂μ) (hT : 0<∫ x,v x ∂μ)
    (hBit : ∀ x,(√(u x)-√(v x))^2≤bernRootSq (y x) (z x))
    (ξ : Measure InteriorField) [IsProbabilityMeasure ξ]
    (hH : Integrable fieldInverse ξ) (h8 : Integrable (fun x => (fieldInverse x)^8) ξ) :
    let f := meanCompatCavity (positiveTilt (μ:=μ) (fun s => u s/(∫ r,u r ∂μ))) y
    let g := meanCompatCavity (positiveTilt (μ:=μ) (fun s => v s/(∫ r,v r ∂μ))) z
    (∫ p,u p ∂μ)*(∫ x,paidRelativeDensity (f x) (g x) (∫ x,f x ∂ξ) (∫ x,g x ∂ξ) ∂ξ) ≤
      40*(∫ x,fieldInverse x ∂ξ)*
        (∫ p : InteriorField × InteriorField, (testB p.1 p.2)^8 *
          |p.1.val-p.2.val|^2 ∂ξ.prod ξ) * (∫ p,bernRootSq (y p) (z p) ∂μ) := by
  let S := ∫ x,u x ∂μ
  let T := ∫ x,v x ∂μ
  let m := positiveTilt (μ:=μ) (fun x => u x/S)
  let n := positiveTilt (μ:=μ) (fun x => v x/T)
  let y' : A × A → ℝ := fun p => y p.1
  let z' : A × A → ℝ := fun p => z p.2
  let W := ∫ p : InteriorField × InteriorField,(testB p.1 p.2)^8*|p.1.val-p.2.val|^2 ∂ξ.prod ξ
  let H := ∫ x,fieldInverse x ∂ξ
  let E := ∫ p,bernRootSq (y p) (z p) ∂μ
  obtain ⟨c,hc,hL,hR,hPay⟩ := oneBitTilt_paidDisplacement hu hv hy hz hU hV hY hZ hS hT hBit
  let _ : IsProbabilityMeasure c := hc
  change Measure.map Prod.fst c=m at hL
  change Measure.map Prod.snd c=n at hR
  have hF : meanCompatCavity c y'=meanCompatCavity m y := by
    funext x
    change (∫ p,(1-x.val*y p.1)⁻¹ ∂c)=∫ r,(1-x.val*y r)⁻¹ ∂m
    rw [← hL]
    have hM : Measurable (fun r => (1-x.val*y r)⁻¹) := (measurable_const.sub (measurable_const.mul hy)).inv
    exact (integral_map measurable_fst.aemeasurable hM.aestronglyMeasurable).symm
  have hG : meanCompatCavity c z'=meanCompatCavity n z := by
    funext x
    change (∫ p,(1-x.val*z p.2)⁻¹ ∂c)=∫ r,(1-x.val*z r)⁻¹ ∂n
    rw [← hR]
    have hM : Measurable (fun r => (1-x.val*z r)⁻¹) := (measurable_const.sub (measurable_const.mul hz)).inv
    exact (integral_map measurable_snd.aemeasurable hM.aestronglyMeasurable).symm
  have hA := continuous_forward_paid_pair c y' z' (hy.comp measurable_fst) (hz.comp measurable_snd)
    (Eventually.of_forall fun q => ⟨hY q.1,hZ q.2⟩) ξ hH h8
  dsimp only at hA
  rw [hF,hG] at hA
  have hH0 : 0≤H := integral_nonneg fieldInverse_nonneg
  have hW0 : 0≤W := integral_nonneg fun p => mul_nonneg (pow_nonneg
    ((fieldInverse_nonneg p.1).trans (le_max_left _ _)) _) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left hA hS.le
  refine h.trans ?_
  change S*(4*H*W*(∫ p,|y p.1-z p.2| ∂c)^2)≤40*H*W*E
  calc
    _ = 4*H*W*(S*(∫ p,|y p.1-z p.2| ∂c)^2) := by ring
    _ ≤ 4*H*W*(10*E) := mul_le_mul_of_nonneg_left hPay
      (mul_nonneg (mul_nonneg (by norm_num) hH0) hW0)
    _ = _ := by ring

#print axioms continuous_forward_oneBit
end Response.SATModel.ReverseReport

