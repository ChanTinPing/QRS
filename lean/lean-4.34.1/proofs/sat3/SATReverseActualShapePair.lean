module

public import SATReverseForwardReader
public import SATReverseInvMoments
public import SATEnergyWholeShapeApproximation
@[expose] public section

/-! A true forward cavity reader test: whenever the pair sampler
preserves both original bare marginals and records the same observed
shape, the weighted discrepancy goes to zero. The sampler itself
supplies the actual conditional law rather than a new independence
assumption. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Set Filter ProbabilityTheory Real Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def barePairGap (p : WholeHalf × WholeHalf) : ℝ := |(p.1 0).val-(p.2 0).val|

theorem barePairGap_measurable : Measurable barePairGap := by
  have hf := (measurable_subtypeVal.comp (measurable_pi_apply 0)).comp
    (measurable_fst : Measurable (Prod.fst : WholeHalf × WholeHalf→WholeHalf))
  have hs := (measurable_subtypeVal.comp (measurable_pi_apply 0)).comp
    (measurable_snd : Measurable (Prod.snd : WholeHalf × WholeHalf→WholeHalf))
  exact continuous_abs.measurable.comp (hf.sub hs)

theorem barePairGap_range (p : WholeHalf × WholeHalf) : barePairGap p∈Icc 0 1 := by
  have h1 := (p.1 0).property
  have h2 := (p.2 0).property
  exact ⟨abs_nonneg _,abs_le.mpr
    ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩⟩

theorem actual_sameShapePair_gap {n : ℕ} (ν : Measure (WholeHalf × WholeHalf)) [IsFiniteMeasure ν]
    (hL : Measure.map Prod.fst ν=wholeBareLaw) (hR : Measure.map Prod.snd ν=wholeBareLaw)
    (hShape : ∀ᵐ p ∂ν,wholeShapeField n p.1=wholeShapeField n p.2) :
    (∫ p,barePairGap p ∂ν) ≤ 2*Real.sqrt ((996/1000:ℝ)^n*(5/2)) := by
  let J := fun p : WholeHalf => |(wholeShapeField n p).val-(p 0).val|
  have hJ : Measurable J := continuous_abs.measurable.comp
    ((measurable_subtypeVal.comp (wholeShapeField_measurable n)).sub
      (measurable_subtypeVal.comp (measurable_pi_apply 0)))
  have hJ1 (p : WholeHalf) : J p≤1 := by
    have h1 := (wholeShapeField n p).property
    have h2 := (p 0).property
    exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩
  have hi : Integrable J wholeBareLaw := (integrable_const (1:ℝ)).mono' hJ.aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (show 0≤J p from abs_nonneg _)]; exact hJ1 p)
  have hiL : Integrable (J ∘ Prod.fst) ν := (integrable_map_measure hJ.aestronglyMeasurable
    measurable_fst.aemeasurable).1 (hL.symm ▸ hi)
  have hiR : Integrable (J ∘ Prod.snd) ν := (integrable_map_measure hJ.aestronglyMeasurable
    measurable_snd.aemeasurable).1 (hR.symm ▸ hi)
  have h0i : Integrable barePairGap ν := (integrable_const (1:ℝ)).mono'
    barePairGap_measurable.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (barePairGap_range p).1]; exact (barePairGap_range p).2)
  have hc : (∫ p,barePairGap p ∂ν)≤∫ p,J p.1+J p.2 ∂ν := by
    refine integral_mono_ae h0i (hiL.add hiR) ?_
    filter_upwards [hShape] with p h
    have ht := abs_sub_le (p.1 0).val (wholeShapeField n p.1).val (p.2 0).val
    rw [abs_sub_comm (p.1 0).val (wholeShapeField n p.1).val,h] at ht
    have hJ' : J p.1=|(wholeShapeField n p.2).val-(p.1 0).val| := by unfold J; rw [h]
    rw [hJ']
    exact ht
  have heL : (∫ p,J p.1 ∂ν)=∫ p,J p ∂wholeBareLaw := by
    rw [← hL]
    exact (integral_map measurable_fst.aemeasurable hJ.aestronglyMeasurable).symm
  have heR : (∫ p,J p.2 ∂ν)=∫ p,J p ∂wholeBareLaw := by
    rw [← hR]
    exact (integral_map measurable_snd.aemeasurable hJ.aestronglyMeasurable).symm
  have hiL' : Integrable (fun p => J p.1) ν := hiL
  have hiR' : Integrable (fun p => J p.2) ν := hiR
  rw [integral_add hiL' hiR',heL,heR,← two_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (true_whole_shapeField_L1 n) (by norm_num))

theorem actual_weighted_sameShapePair_vanishes
    (ν : ℕ → Measure (WholeHalf × WholeHalf)) [∀ n,IsFiniteMeasure (ν n)]
    (hL : ∀ n,Measure.map Prod.fst (ν n)=wholeBareLaw)
    (hR : ∀ n,Measure.map Prod.snd (ν n)=wholeBareLaw)
    (hShape : ∀ n,∀ᵐ p ∂ν n,wholeShapeField n p.1=wholeShapeField n p.2)
    (w : ℕ → (WholeHalf × WholeHalf) → ℝ) (M : ℝ) (hM : 0≤M)
    (hw : ∀ n,Integrable (w n) (ν n)) (hw2 : ∀ n,Integrable (fun p => (w n p)^2) (ν n))
    (hW : ∀ n,∀ᵐ p ∂ν n,0≤w n p) (hB : ∀ n,(∫ p,(w n p)^2 ∂ν n)≤M) :
    Tendsto (fun n => ∫ p,w n p * (barePairGap p)^2 ∂ν n) atTop (𝓝 0) := by
  have hd (n : ℕ) : Integrable barePairGap (ν n) :=
    (integrable_const (1:ℝ)).mono' barePairGap_measurable.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (barePairGap_range p).1]; exact (barePairGap_range p).2)
  have hD : Tendsto (fun n => ∫ p,barePairGap p ∂ν n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤996/1000)
      (by norm_num : (996/1000:ℝ)<1)).mul_const (5/2:ℝ)
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
    have hz := hh.const_mul (2:ℝ)
    simp only [zero_mul,Real.sqrt_zero,mul_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => integral_nonneg (fun _ => abs_nonneg _))
      (fun n => actual_sameShapePair_gap (ν n) (hL n) (hR n) (hShape n))
  exact weighted_reader_vanishes ν w (fun _ => barePairGap) M hM hw hd hw2
    (fun n => (hW n).mono (fun p h => ⟨h,(barePairGap_range p).1,(barePairGap_range p).2⟩)) hB hD

#print axioms actual_sameShapePair_gap
#print axioms actual_weighted_sameShapePair_vanishes
end Response.SATModel.ReverseReport

