module

public import SATReverseActualWindowFrontier
@[expose] public section

/-! Replacing each complete frontier window by its scalar root field
retains the same bare prefix and preserves its original Poisson law.
The leaf charge computed after refreshing a complete window is thus the
same physical charge as refreshing its stationary scalar input. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Response.ER
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem actual_windowField_prior (k : ℕ) :
    Measure.map (windowField k) (bareWindowLaw k).toMeasure =
      Response.SATModel.Boundary.prior.toMeasure := by
  induction k with
  | zero => exact Measure.map_id
  | succ k ih =>
    have h : windowField (k+1)=windowField k ∘ coarseWindow k := funext (fun z=>
      (coarseWindow_preserves_field k z).symm)
    rw [h,← Measure.map_map (windowField_meas k) (coarseWindow_meas k),bareWindowLaw_projective,ih]

def cutCollapse (k : ℕ) : (d : ℕ) → FieldWindow (k+d) → FieldWindow d
  | 0,z => windowField k z
  | d+1,z =>
    Prod.map (rawRead (Prod.map (cutCollapse k d) (cutCollapse k d)))
      (rawRead (Prod.map (cutCollapse k d) (cutCollapse k d))) z

theorem cutCollapse_measurable (k d : ℕ) : Measurable (cutCollapse k d) := by
  induction d with
  | zero => exact windowField_meas k
  | succ d ih => exact (rawRead_meas (ih.prodMap ih)).prodMap (rawRead_meas (ih.prodMap ih))

theorem cutCollapse_shape (k d : ℕ) (w : FieldWindow (k+d)) :
    readBareShape d (cutCollapse k d w)=readWindowPrefix k d w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases w with ⟨⟨m,u⟩,⟨n,v⟩⟩
    rw [cutCollapse,readBareShape,readWindowPrefix]
    simp [rawRead]
    exact ⟨funext (fun i=>Prod.ext (ih (u i).1) (ih (u i).2)),
      funext (fun i=>Prod.ext (ih (v i).1) (ih (v i).2))⟩

theorem cutCollapse_actual_law (k d : ℕ) :
    Measure.map (cutCollapse k d) (bareWindowLaw (k+d)).toMeasure =
      (bareWindowLaw d).toMeasure := by
  induction d with
  | zero => exact actual_windowField_prior k
  | succ d ih =>
    let p : ProbabilityMeasure (FieldWindow (k+d)×FieldWindow (k+d)) :=
      ⟨(bareWindowLaw (k+d)).toMeasure.prod (bareWindowLaw (k+d)).toMeasure,inferInstance⟩
    let q : ProbabilityMeasure (FieldWindow d×FieldWindow d) :=
      ⟨(bareWindowLaw d).toMeasure.prod (bareWindowLaw d).toMeasure,inferInstance⟩
    let a := (countedPoisson Response.SATModel.Boundary.rate p).toMeasure
    let b := (countedPoisson Response.SATModel.Boundary.rate q).toMeasure
    let f := Prod.map (cutCollapse k d) (cutCollapse k d)
    have hf : Measurable f := (cutCollapse_measurable k d).prodMap (cutCollapse_measurable k d)
    have hq : ProbabilityMeasure.map p f=q := by
      apply Subtype.ext
      change Measure.map f ((bareWindowLaw (k+d)).toMeasure.prod (bareWindowLaw (k+d)).toMeasure) = _
      rw [← Measure.map_prod_map _ _ (cutCollapse_measurable k d) (cutCollapse_measurable k d),ih]
    have hA : Measure.map (rawRead f) a = b := by
      change _ = (countedPoisson Response.SATModel.Boundary.rate q).toMeasure
      rw [← hq]
      exact countedPoisson_map _ p hf
    change Measure.map (Prod.map (rawRead f) (rawRead f)) (a.prod a) = b.prod b
    rw [← Measure.map_prod_map _ _ (rawRead_meas hf) (rawRead_meas hf),hA]

theorem actualCutMass_independent (k d : ℕ) (s : BareShape d) :
    actualCutMass k d s = actualShapeMass d s := by
  unfold actualCutMass actualShapeMass
  rw [← cutCollapse_actual_law k d,
    Measure.map_apply (cutCollapse_measurable k d)
      (reportFibre_measurable (readBareShape_measurable d) s)]
  congr 1
  ext w
  change readWindowPrefix k d w = s ↔ readBareShape d (cutCollapse k d w) = s
  rw [cutCollapse_shape]

#print axioms actual_windowField_prior
#print axioms cutCollapse_actual_law
#print axioms actualCutMass_independent
end Response.SATModel.ReverseReport
