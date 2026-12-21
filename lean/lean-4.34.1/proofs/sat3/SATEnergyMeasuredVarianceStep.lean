module

public import SATEnergyMeasuredResampling
@[expose] public section

/-! The first exact Efron--Stein identity on the genuine continuous finite
product: integrating out one coordinate loses half of that coordinate's
mean two-replica squared defect. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {n : ℕ}

def actualEffectAt (i : Fin (n+1)) (f : (Fin (n+1)→Ω) → ℝ) : ℝ :=
  ∫ a,∫ x,(f a-f (Function.update a i x))^2 ∂μ ∂piReport μ (n+1)

def stationaryVar {S : Type} [MeasurableSpace S] (P : Measure S) (f : S → ℝ) : ℝ :=
  (∫ a,f a^2 ∂P)-(∫ a,f a ∂P)^2

theorem actualEffectAt_eq (i : Fin (n+1)) (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ a,‖f a‖≤K) :
    actualEffectAt μ i f / 2 = (∫ a,f a^2 ∂piReport μ (n+1)) -
       (∫ a,(actualIntegrateAt μ i f a)^2 ∂piReport μ (n+1)) := by
  let T := piReport μ (n+1)
  let g := actualIntegrateAt μ i f
  let F := fun a => f a^2
  have hF : Measurable F := hf.pow_const _
  have hb (a : Fin (n+1)→Ω) : ‖F a‖≤K^2 := by
    unfold F
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK a) _
  have hg : Measurable g := actualIntegrateAt_measurable μ i f hf
  have hB := actualIntegrateAt_bound μ i f hf hK
  have hmul (a : Fin (n+1)→Ω) : ‖f a*g a‖≤K*K := by
    have hK' := (norm_nonneg (f a)).trans (hK a)
    rw [norm_mul]
    exact mul_le_mul (hK a) (hB a) (norm_nonneg _) hK'
  have hI : Integrable (fun a => f a*g a) T := uniformBound_integrable T _ (hf.mul hg) hmul
  have hS : Integrable F T := boundedSq_integrable T f hf hK
  have hT : Integrable (actualIntegrateAt μ i F) T :=
    uniformBound_integrable T _ (actualIntegrateAt_measurable μ i F hF)
      (actualIntegrateAt_bound μ i F hF hb)
  have hb' : (∫ a,actualIntegrateAt μ i F a ∂T) = ∫ a,F a ∂T := actualTensor_refresh μ i F hF hb
  have hcross : (∫ a,f a*g a ∂T) = ∫ a,g a^2 ∂T := by
    have h := actualTensor_refresh μ i (fun a => f a*g a) (hf.mul hg) hmul
    rw [← h]
    apply integral_congr_ae
    refine .of_forall (fun a => ?_)
    unfold actualIntegrateAt
    have he (x : Ω) : g (Function.update a i x)=g a := actualIntegrateAt_update μ i f a x
    simp_rw [he,integral_mul_const]
    change g a*g a=g a^2
    ring
  have he (a : Fin (n+1)→Ω) :
      (∫ x,(f a-f (Function.update a i x))^2 ∂μ) =
        F a-2*(f a*g a)+actualIntegrateAt μ i F a := by
    let b := fun x => f (Function.update a i x)
    have hq : Measurable b := hf.comp (measurable_update (a:=i) a)
    have hj : Integrable b μ := uniformBound_integrable μ b hq (fun _ => hK _)
    change (∫ x,(f a-b x)^2 ∂μ)=_
    simp_rw [show ∀ x,(f a-b x)^2 = (f a)^2-(2*f a)*b x+b x^2 from fun _ => by ring]
    rw [integral_sub_add_real μ (fun _ => (f a)^2) (fun x => (2*f a)*b x) (fun x => b x^2)
      (integrable_const _) (hj.const_mul _) (boundedSq_integrable μ b hq (fun _ => hK _)),
      integral_const_mul,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change F a-(2*f a)*g a+actualIntegrateAt μ i F a=_
    ring
  unfold actualEffectAt
  simp_rw [he]
  change (∫ a,F a-2*(f a*g a)+actualIntegrateAt μ i F a ∂T)/2=
    (∫ a,F a ∂T)-(∫ a,g a^2 ∂T)
  rw [integral_sub_add_real T F (fun a => 2*(f a*g a)) (actualIntegrateAt μ i F)
    hS (hI.const_mul 2) hT,integral_const_mul,hcross,hb']
  ring

theorem actualVariance_step (i : Fin (n+1)) (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ a,‖f a‖≤K) :
    stationaryVar (piReport μ (n+1)) f =
      stationaryVar (piReport μ (n+1)) (actualIntegrateAt μ i f)+actualEffectAt μ i f/2 := by
  unfold stationaryVar
  rw [actualEffectAt_eq μ i f hf hK,actualTensor_refresh μ i f hf hK]
  ring

#print axioms actualEffectAt_eq
#print axioms actualVariance_step
end Response.SATModel.EnergyBridge