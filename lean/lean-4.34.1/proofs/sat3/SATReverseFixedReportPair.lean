module

public import SATReverseActualShapePair
public import Mathlib.MeasureTheory.Measure.Sum
@[expose] public section

/-! Two independent completions inside the actual observed report
fibre, with exactly the original two marginals. The readout alphabet
may be any countable discrete type, including finite tree labels with
bits and orientations. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter ProbabilityTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A J : Type*} [MeasurableSpace A] [MeasurableSpace J]
variable (μ : Measure A) (f : A → J)

def fibrePart (j : J) : Measure A := μ.restrict (f ⁻¹' {j})
def fixedReportPairAt (j : J) : Measure (A × A) :=
  let m := fibrePart μ f j
  (m univ)⁻¹ • m.prod m

def fixedReportPair : Measure (A × A) := Measure.sum (fixedReportPairAt μ f)

omit [MeasurableSpace J] in
theorem fixedReportPair_fst_at [IsFiniteMeasure μ] (j : J) :
    Measure.map Prod.fst (fixedReportPairAt μ f j)=fibrePart μ f j := by
  let m := fibrePart μ f j
  let _ : IsFiniteMeasure m := by unfold m fibrePart; infer_instance
  change Measure.map Prod.fst ((m univ)⁻¹ • m.prod m)=m
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,smul_smul]
  by_cases h : m univ=0
  · have hz := Measure.measure_univ_eq_zero.mp h
    simp [hz]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _),one_smul]

omit [MeasurableSpace J] in
theorem fixedReportPair_snd_at [IsFiniteMeasure μ] (j : J) :
    Measure.map Prod.snd (fixedReportPairAt μ f j)=fibrePart μ f j := by
  let m := fibrePart μ f j
  let _ : IsFiniteMeasure m := by unfold m fibrePart; infer_instance
  change Measure.map Prod.snd ((m univ)⁻¹ • m.prod m)=m
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,smul_smul]
  by_cases h : m univ=0
  · have hz := Measure.measure_univ_eq_zero.mp h
    simp [hz]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _),one_smul]

theorem fibrePart_sum [Countable J] [MeasurableSingletonClass J] (hf : Measurable f) :
    (Measure.sum (fibrePart μ f))=μ := by
  have hm (j : J) : MeasurableSet (f ⁻¹' {j}) := (measurableSet_singleton j).preimage hf
  have hd : Pairwise (fun i j : J => Disjoint (f ⁻¹' {i}) (f ⁻¹' {j})) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hi hj => ?_)
    exact hij (hi.symm.trans hj)
  have hU : (⋃ j : J,f ⁻¹' {j})=univ := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_singleton_iff,mem_univ,iff_true]
    exact ⟨f x,rfl⟩
  unfold fibrePart
  rw [← Measure.restrict_iUnion hd hm,hU,Measure.restrict_univ]

theorem fixedReportPair_fst [IsFiniteMeasure μ] [Countable J] [MeasurableSingletonClass J]
    (hf : Measurable f) : Measure.map Prod.fst (fixedReportPair μ f)=μ := by
  unfold fixedReportPair
  rw [Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [fixedReportPair_fst_at]
  exact fibrePart_sum μ f hf

theorem fixedReportPair_snd [IsFiniteMeasure μ] [Countable J] [MeasurableSingletonClass J]
    (hf : Measurable f) : Measure.map Prod.snd (fixedReportPair μ f)=μ := by
  unfold fixedReportPair
  rw [Measure.map_sum measurable_snd.aemeasurable]
  simp_rw [fixedReportPair_snd_at]
  exact fibrePart_sum μ f hf

theorem fixedReportPair_probability [IsProbabilityMeasure μ] [Countable J] [MeasurableSingletonClass J]
    (hf : Measurable f) : IsProbabilityMeasure (fixedReportPair μ f) := by
  refine ⟨?_⟩
  have he := congrArg (fun m : Measure A => m univ) (fixedReportPair_fst μ f hf)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at he
  exact he.trans measure_univ

theorem fixedReportPair_same_report [IsFiniteMeasure μ] [Countable J] [MeasurableSingletonClass J]
    (hf : Measurable f) : ∀ᵐ p ∂fixedReportPair μ f,f p.1=f p.2 := by
  unfold fixedReportPair
  apply Measure.ae_sum_iff.2
  intro j
  let m := fibrePart μ f j
  let _ : IsFiniteMeasure m := by unfold m fibrePart; infer_instance
  have hj : ∀ᵐ x ∂m,f x=j := ae_restrict_mem ((measurableSet_singleton j).preimage hf)
  change ∀ᵐ p ∂(m univ)⁻¹ • m.prod m,f p.1=f p.2
  exact Measure.ae_smul_measure
    (((Measure.quasiMeasurePreserving_fst.ae hj).and (Measure.quasiMeasurePreserving_snd.ae hj)).mono
      (fun p hp => hp.1.trans hp.2.symm)) ((m univ)⁻¹ : ℝ≥0∞)

#print axioms fixedReportPair_same_report
#print axioms fixedReportPair_fst
#print axioms fixedReportPair_snd
end Response.SATModel.ReverseReport

