module

public import SATReverseBitComparison
@[expose] public section

/-! Original signed law, disintegrated before compatibility.
In particular no factor from a possibly tiny selected fibre appears. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def baseFactor : ℝ≥0∞ := massFactor * ENNReal.ofReal (1/2)

theorem baseFactor_ne : baseFactor ≠ 0 := mul_ne_zero massFactor_ne (by positivity)

theorem baseFactor_fin : baseFactor ≠ ∞ := by
  unfold baseFactor massFactor
  finiteness

def paidPoint (d : ℕ) (g : SignedLiteralEdgeReport d → ℝ≥0∞)
    (p : VariableRecord × ClauseRecord) :=
  edgeReadWeight p * (g (edgePoint d false p) + g (edgePoint d true p))

theorem paidPoint_meas (d : ℕ) (g : SignedLiteralEdgeReport d → ℝ≥0∞) :
    Measurable (paidPoint d g) :=
  edgeReadWeight_measurable.mul (((measurable_of_countable g).comp (edgePoint_meas _ _)).add
    ((measurable_of_countable g).comp (edgePoint_meas _ _)))

theorem common_integral (d : ℕ) (g : SignedLiteralEdgeReport d → ℝ≥0∞) :
    (∫⁻ a,g a ∂realSignedSocketIntensity d) =
      baseFactor * ∫⁻ p,paidPoint d g p ∂variableCavityRecordLaw.prod clauseCavityRecordLaw := by
  let v := fun p : VariableRecord × ClauseRecord=>
    g (edgePoint d false p) + g (edgePoint d true p)
  have hv : Measurable v := ((measurable_of_countable g).comp (edgePoint_meas _ _)).add
    ((measurable_of_countable g).comp (edgePoint_meas _ _))
  have he : (∫⁻ p,paidPoint d g p ∂variableCavityRecordLaw.prod clauseCavityRecordLaw) =
      ∫⁻ z,v (bipartiteSplit z) ∂rootedClauseWarningLaw := by
    rw [← lintegral_map hv bipartiteSplit_measurable,split_rootedActualEdge,
      lintegral_withDensity_eq_lintegral_mul _ edgeReadWeight_measurable hv]
    rfl
  have hM : Measurable (fun z=>g (signedActualEdgeReport d z)) := (measurable_of_countable g).comp (signedActualEdgeReport_measurable d)
  rw [he,realSignedSocketIntensity,lintegral_smul_measure,signedActualEdgeLaw,
    lintegral_map (measurable_of_countable g) (signedActualEdgeReport_measurable d),
    lintegral_prod _ hM.aemeasurable]
  simp only [fairBitLaw_as_measure,lintegral_smul_measure,lintegral_add_measure,lintegral_dirac]
  have hm : Measurable (fun z : LiteralEdgeWorld=>v (bipartiteSplit z)) :=
    hv.comp bipartiteSplit_measurable
  rw [baseFactor,mul_assoc,←lintegral_const_mul _ hm]
  rfl

theorem positive_cell {A I : Type*} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] (μ : Measure A) {f : A → I} (hf : Measurable f) :
    ∀ᵐ a ∂μ, μ (f ⁻¹' {f a}) ≠ 0 := by
  have h : ∀ᵐ i ∂μ.map f, μ.map f {i} ≠ 0 := ae_iff_of_countable.mpr fun _ u=>u
  filter_upwards [(ae_map_iff hf.aemeasurable (Set.to_countable _).measurableSet).mp h] with a ha
  rw [←Measure.map_apply hf (measurableSet_singleton _)]
  exact ha

#print axioms common_integral
#print axioms positive_cell
end Response.SATModel.ReverseReport
