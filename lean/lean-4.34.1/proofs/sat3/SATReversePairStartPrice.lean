module

public import SATReverseSiblingSwap
public import SATReverseBareConcealment
public import SATReverseHellingerLimit
@[expose] public section

/-! At initial distance zero conceal both child shapes. The unchanged
input here is only the bit. We do not replace its tilt with a cavity
payment against some other (untilted) sampler. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
theorem reverseRefreshBill_independent
    (ξ : Measure A) [IsProbabilityMeasure ξ] {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (ν τ : Measure U) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hAC : ν ≪ τ) {y : U→ℝ} (hy : Measurable y) (hY : ∀ u,y u∈Icc 0 1) (b : Bool) :
    reverseRefreshBill ξ x ν τ y b ≤ reverseRefreshFactor ξ x * 2 := by
  refine (reverseRefreshBill_bound ξ hx hH h8
    (measurePreserving_fst (μ:=ν) (ν:=τ)) measurePreserving_snd hAC hy hY b).trans ?_
  refine mul_le_mul' le_rfl ?_
  refine le_trans (b:=∫⁻ _p,(2:ℝ≥0∞) ∂ν.prod τ) (lintegral_mono ?_) (by simp)
  intro p
  simpa using ENNReal.ofReal_le_ofReal (bernRootSq_bounded (hY p.1) (hY p.2)).2

theorem finiteBareCell_ac (n : ℕ) (s : BareShape n) :
    finiteBareCell n s ≪ (bareWindowLaw n).toMeasure :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem full_conceal_law (n : ℕ) (s : BareShape n) :
    (BareConcealment.conceal n s).law=(bareWindowLaw n).toMeasure :=
  ProbabilityTheory.cond_univ (bareWindowLaw n).toMeasure

def rootPairToll (n : ℕ) (ξ : Measure A) (x : A→InteriorField)
    (s t : BareShape n) (b : Bool) :=
  (actualShapeMass n s*actualShapeMass n t)*
    reverseRefreshBill ξ x ((finiteBareCell n s).prod (finiteBareCell n t))
      ((bareWindowLaw n).toMeasure.prod (bareWindowLaw n).toMeasure)
      (pairCutRead n) b

theorem rootPairToll_le (n : ℕ) (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x) (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ)
    (s t : BareShape n) (b : Bool) :
    rootPairToll n ξ x s t b ≤
      (actualShapeMass n s*actualShapeMass n t)*(reverseRefreshFactor ξ x*2) := by
  unfold rootPairToll
  by_cases hs : actualShapeMass n s=0
  · simp only [hs,zero_mul,le_refl]
  by_cases ht : actualShapeMass n t=0
  · simp only [ht,mul_zero,zero_mul,le_refl]
  let _ : IsProbabilityMeasure (finiteBareCell n s) := cond_isProbabilityMeasure hs
  let _ : IsProbabilityMeasure (finiteBareCell n t) := cond_isProbabilityMeasure ht
  exact mul_le_mul' le_rfl (reverseRefreshBill_independent ξ hx hH h8 _ _
    ((finiteBareCell_ac n s).prod (finiteBareCell_ac n t)) (pairCutRead_meas n) (pairCutRead_mem n) b)

theorem rootPairToll_sum (n : ℕ) (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x) (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) (b : Bool) :
    (∑' s,∑' t,rootPairToll n ξ x s t b) ≤ reverseRefreshFactor ξ x * 2 := by
  have hsum : (∑' s,actualShapeMass n s) = 1 :=
    reportCell_mass_sum _ (readBareShape_measurable n)
  refine ((_root_.tsum_le_tsum (α := ENNReal)) fun s=>(_root_.tsum_le_tsum (α := ENNReal)) fun t=>
    rootPairToll_le n ξ hx hH h8 s t b).trans_eq ?_
  have hinner (s : BareShape n) :
      (∑' t,actualShapeMass n s * actualShapeMass n t * (reverseRefreshFactor ξ x * 2)) =
      actualShapeMass n s * (reverseRefreshFactor ξ x * 2) := by
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,hsum,mul_one]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right,hsum,one_mul]

#print axioms rootPairToll_sum
end Response.SATModel.ReverseReport
