module

public import SATReverseOraclePort
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ}

instance signs_prob : IsProbabilityMeasure signs := by unfold signs; infer_instance
instance signPair_prob : IsProbabilityMeasure signPair := by unfold signPair; infer_instance

theorem keep_ink (i : Fin 3) (w : SignedClauseWorld) :
    keepTilt d (ink d w i) =
    keepTilt d (edgePoint d false (bipartiteSplit (literalClauseFront i w.1))) := rfl

theorem outer_tilt (d : ℕ) (G : ClauseRecord → ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ p,ENNReal.ofReal (keepTilt d (edgePoint d false p)) * G p.2
      ∂(variableCavityRecordLaw.prod clauseCavityRecordLaw).withDensity edgeReadWeight) =
    ∫⁻ c,ENNReal.ofReal (residual d c) * G c ∂clauseCavityRecordLaw := by
  have hf := ((measurable_of_countable (keepTilt d)).comp (edgePoint_meas d false)).ennreal_ofReal
  have hh : Measurable (fun p=>ENNReal.ofReal (keepTilt d (edgePoint d false p))*G p.2) := hf.mul (hg.comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ edgeReadWeight_measurable hh,
    lintegral_prod_symm _ (edgeReadWeight_measurable.mul hh).aemeasurable]
  apply lintegral_congr
  intro c
  simp only [Pi.mul_apply,←mul_assoc]
  erw [lintegral_mul_const _ ((edgeReadWeight_measurable.mul hf).comp measurable_prodMk_right),
    kept_tilt]

def imprint (d : ℕ) (g : Surface d→ℝ≥0∞) (c : ClauseRecord) :=
  ∫⁻ z,g (plate d c z) ∂signPair

theorem imprint_meas (g : Surface d→ℝ≥0∞) : Measurable (imprint d g) :=
  (show Measurable (Function.uncurry fun c z=>g (plate d c z)) from
    (measurable_of_countable g).comp (plate_meas d)).lintegral_prod_right

theorem actual_tilt (i : Fin 3) (g : Surface d → ℝ≥0∞) :
    (∫⁻ w,ENNReal.ofReal (keepTilt d (ink d w i)) * g (face i (ink d w))
      ∂actualClauseSignedWordBase) =
    ∫⁻ c,ENNReal.ofReal (residual d c) * imprint d g c ∂clauseCavityRecordLaw := by
  let f := fun p : VariableRecord × ClauseRecord=>
    ENNReal.ofReal (keepTilt d (edgePoint d false p)) * imprint d g p.2
  have hf : Measurable f := (((measurable_of_countable (keepTilt d)).comp (edgePoint_meas d false)).ennreal_ofReal).mul
    ((imprint_meas g).comp measurable_snd)
  have hmc : Measurable (fun w=>ENNReal.ofReal (keepTilt d (ink d w i))*g (face i (ink d w))) :=
    (measurable_of_countable (fun r : Triple d=>ENNReal.ofReal (keepTilt d (r i))*g (face i r))).comp (ink_meas d)
  rw [← outer_tilt d _ (imprint_meas g),←split_rootedActualEdge,
    lintegral_map hf bipartiteSplit_measurable,
    ←(literalFront_rooted_preserving i).map_eq,lintegral_map (show Measurable (fun a : LiteralEdgeWorld=>f (bipartiteSplit a)) from hf.comp bipartiteSplit_measurable)
      (literalFront_rooted_preserving i).measurable,actualClauseSignedWordBase,
    lintegral_prod _ hmc.aemeasurable]
  apply lintegral_congr
  intro w
  simp only [keep_ink,ink_face,f,imprint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [←(signs_preserving i).map_eq,lintegral_map (measurable_of_countable _) (signs_preserving i).measurable]
  rfl

#print axioms outer_tilt
#print axioms actual_tilt
end Response.SATModel.ReverseReport.Cavity
