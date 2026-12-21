module

public import SATEnergyBareWindowProjective
@[expose] public section

/-!
# Every actual bare window uses the same AV prior and independent arms

Projection preserves the literal root field. Consequently its law is
the chosen scalar prior at every depth, and the two survival-arm
products in a nonempty window have the true iid arm law. This verifies
the bare-law part of the relay calibration without treating observed
softness or assignment histories as independent.
-/
noncomputable section
open MeasureTheory Response.ER Response.SATModel
namespace Response.SATModel.EnergyBridge

theorem windowField_marginal (d : ℕ) :
    Measure.map (windowField d) (bareWindowLaw d).toMeasure = Boundary.prior.toMeasure := by
  induction d with
  | zero =>
    change Measure.map id Boundary.prior.toMeasure = Boundary.prior.toMeasure
    exact Measure.map_id
  | succ d ih =>
    have he : windowField (d+1) = windowField d ∘ coarseWindow d :=
      funext (fun p => (coarseWindow_preserves_field d p).symm)
    rw [he,← Measure.map_map (windowField_meas d) (coarseWindow_meas d),bareWindowLaw_projective,ih]

def windowArms (d : ℕ) (s : FieldWindow (d+1)) : Response.SAT.Input :=
  let f := rawRead (Prod.map (windowField d) (windowField d))
  (bareArmValue (f s.1),bareArmValue (f s.2))

theorem windowArms_measurable (d : ℕ) : Measurable (windowArms d) := by
  let f := rawRead (Prod.map (windowField d) (windowField d))
  have hf : Measurable f := rawRead_meas ((windowField_meas d).prodMap (windowField_meas d))
  exact (bareArmValue_meas.comp hf).prodMap (bareArmValue_meas.comp hf)

theorem windowArms_real_law (d : ℕ) :
    Measure.map (windowArms d) (bareWindowLaw (d+1)).toMeasure =
      Response.SAT.independent (Response.SAT.armPrior Boundary.rate Boundary.prior)
        (Response.SAT.armPrior Boundary.rate Boundary.prior) := by
  let q := (bareWindowLaw d).toMeasure
  let p : ProbabilityMeasure (FieldWindow d × FieldWindow d) := ⟨q.prod q,inferInstance⟩
  let a := (countedPoisson Boundary.rate p).toMeasure
  let P : ProbabilityMeasure Response.SAT.Input :=
    ⟨Response.SAT.independent Boundary.prior Boundary.prior,inferInstance⟩
  let g := Prod.map (windowField d) (windowField d)
  have hg : Measurable g := (windowField_meas d).prodMap (windowField_meas d)
  have hu : ProbabilityMeasure.map p g = P := by
    apply Subtype.ext
    change Measure.map g (q.prod q) = Boundary.prior.toMeasure.prod Boundary.prior.toMeasure
    rw [← Measure.map_prod_map _ _ (windowField_meas d) (windowField_meas d),windowField_marginal]
  have h₁ : Measure.map (rawRead g) a = (countedPoisson Boundary.rate P).toMeasure :=
    (countedPoisson_map Boundary.rate p hg).trans (by rw [hu])
  have h₂ : Measure.map (bareArmValue ∘ rawRead g) a =
      (Response.SAT.armPrior Boundary.rate Boundary.prior).toMeasure := by
    rw [← Measure.map_map bareArmValue_meas (rawRead_meas hg),h₁]
    exact (counted_readArm Boundary.prior Boundary.rate).trans
      (congrArg ProbabilityMeasure.toMeasure (physicalArm_prior_Poisson Boundary.prior Boundary.rate))
  let _ : MeasurableSpace (CountedReport (FieldWindow d × FieldWindow d) ×
      CountedReport (FieldWindow d × FieldWindow d)) := fieldWindowSpace (d+1)
  change Measure.map (Prod.map (bareArmValue ∘ rawRead g) (bareArmValue ∘ rawRead g)) (a.prod a) = _
  rw [← Measure.map_prod_map _ _ (bareArmValue_meas.comp (rawRead_meas hg))
    (bareArmValue_meas.comp (rawRead_meas hg)),h₂]
  rfl

#print axioms windowField_marginal
#print axioms windowArms_real_law
end Response.SATModel.EnergyBridge
