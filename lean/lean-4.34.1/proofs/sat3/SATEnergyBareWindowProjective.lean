module

public import SATEnergyCountedPoisson
@[expose] public section

/-!
# Finite stationary bare Poisson windows have exact coarse laws

The random object retains both signed counts and all child windows.
At depth zero it is the true stationary AV field. Each extension
independently generates its physical children, then defines the root
field from all surviving-product factors. Erasing the bottom replaces
each erased window by its own field and preserves the entire earlier
window law.
-/
noncomputable section
open scoped Classical ENNReal
namespace Response.SATModel.EnergyBridge
open MeasureTheory Response.ER Response.SATModel

def bareArmValue (p : CountedReport Response.SAT.Input) : UnitInterval := physicalArm p.2

theorem bareArmValue_meas : Measurable bareArmValue :=
  measurable_of_sigma_components (fun _ => physicalArm_meas)

theorem counted_readArm (ρ : Law) (d : ℝ) :
    let P : ProbabilityMeasure Response.SAT.Input := ⟨Response.SAT.independent ρ ρ,inferInstance⟩
    Measure.map bareArmValue (countedPoisson d P).toMeasure =
      (Response.SAT.poissonMix d (physicalArmLaw ρ)).toMeasure := by
  intro P
  change Measure.map bareArmValue (Measure.sum (fun k =>
      ENNReal.ofReal (poissonMass (max d 0) k) • (arityLayer P k).toMeasure)) =
    Measure.sum (fun k => ENNReal.ofReal (poissonMass (max d 0) k) • (physicalArmLaw ρ k).toMeasure)
  rw [Measure.map_sum bareArmValue_meas.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul _ bareArmValue_meas.aemeasurable]
  congr 1
  change Measure.map bareArmValue (Measure.map (Sigma.mk k) (piReport P.toMeasure k)) =
    Measure.map physicalArm (piReport (Response.SAT.independent ρ ρ) k)
  rw [Measure.map_map bareArmValue_meas (measurable_sigma_mk_of k)]
  rfl

@[reducible] def FieldWindow : ℕ → Type
  | 0 => UnitInterval
  | d+1 => CountedReport (FieldWindow d × FieldWindow d) × CountedReport (FieldWindow d × FieldWindow d)

@[instance_reducible] instance fieldWindowSpace (d : ℕ) : MeasurableSpace (FieldWindow d) := by
  induction d with
  | zero => exact inferInstanceAs (MeasurableSpace UnitInterval)
  | succ d ih =>
    letI : MeasurableSpace (FieldWindow d) := ih
    exact inferInstanceAs (MeasurableSpace
      (CountedReport (FieldWindow d × FieldWindow d) × CountedReport (FieldWindow d × FieldWindow d)))

def windowField : (d : ℕ) → FieldWindow d → UnitInterval
  | 0,p => p
  | d+1,p =>
    let f := rawRead (Prod.map (windowField d) (windowField d))
    Response.SAT.report (bareArmValue (f p.1)) (bareArmValue (f p.2))

theorem windowField_meas (d : ℕ) : Measurable (windowField d) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih =>
    let f := rawRead (Prod.map (windowField d) (windowField d))
    let T := CountedReport (FieldWindow d × FieldWindow d)
    have hf : Measurable (fun u : T => bareArmValue (f u)) :=
      bareArmValue_meas.comp (rawRead_meas (ih.prodMap ih))
    have h₁ : Measurable (fun p : T × T => bareArmValue (f p.1)) := hf.comp measurable_fst
    have h₂ : Measurable (fun p : T × T => bareArmValue (f p.2)) := hf.comp measurable_snd
    have hp : Measurable (fun p : T × T => (bareArmValue (f p.1), bareArmValue (f p.2))) :=
      h₁.prodMk h₂
    change Measurable (Function.uncurry Response.SAT.report ∘
      (fun p : T × T => (bareArmValue (f p.1), bareArmValue (f p.2))))
    exact Measurable.comp Response.SAT.report_meas hp

def bareWindowLaw : (d : ℕ) → ProbabilityMeasure (FieldWindow d)
  | 0 => Boundary.prior
  | d+1 =>
    let q := bareWindowLaw d
    let p : ProbabilityMeasure (FieldWindow d × FieldWindow d) := ⟨q.toMeasure.prod q.toMeasure,inferInstance⟩
    let a := countedPoisson Boundary.rate p
    haveI : IsProbabilityMeasure a.toMeasure := a.property
    ⟨a.toMeasure.prod a.toMeasure,inferInstance⟩

def coarseWindow : (d : ℕ) → FieldWindow (d+1) → FieldWindow d
  | 0,p => windowField 1 p
  | d+1,p => Prod.map (rawRead (Prod.map (coarseWindow d) (coarseWindow d)))
      (rawRead (Prod.map (coarseWindow d) (coarseWindow d))) p

theorem coarseWindow_meas (d : ℕ) : Measurable (coarseWindow d) := by
  induction d with
  | zero => exact windowField_meas 1
  | succ d ih => exact (rawRead_meas (ih.prodMap ih)).prodMap (rawRead_meas (ih.prodMap ih))

theorem coarseWindow_preserves_field (d : ℕ) (s : FieldWindow (d+1)) :
    windowField d (coarseWindow d s) = windowField (d+1) s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Response.SAT.report
      (bareArmValue (rawRead (Prod.map (windowField d) (windowField d))
        (rawRead (Prod.map (coarseWindow d) (coarseWindow d)) s.1)))
      (bareArmValue (rawRead (Prod.map (windowField d) (windowField d))
        (rawRead (Prod.map (coarseWindow d) (coarseWindow d)) s.2))) = _
    have he (p : CountedReport (FieldWindow (d+1) × FieldWindow (d+1))) :
        rawRead (Prod.map (windowField d) (windowField d)) (rawRead
          (Prod.map (coarseWindow d) (coarseWindow d)) p) =
        rawRead (Prod.map (windowField (d+1)) (windowField (d+1))) p := by
      change (⟨p.1,fun i => (windowField d (coarseWindow d (p.2 i).1), windowField d (coarseWindow d (p.2 i).2))⟩ :
        CountedReport Response.SAT.Input) =
        ⟨p.1,fun i => (windowField (d+1) (p.2 i).1,windowField (d+1) (p.2 i).2)⟩
      simp_rw [ih]
    rw [he,he]
    rfl

theorem bareWindowLaw_projective (d : ℕ) :
    Measure.map (coarseWindow d) (bareWindowLaw (d+1)).toMeasure = (bareWindowLaw d).toMeasure := by
  induction d with
  | zero =>
    let P : ProbabilityMeasure Response.SAT.Input :=
      ⟨Response.SAT.independent Boundary.prior Boundary.prior,inferInstance⟩
    let a := (countedPoisson Boundary.rate P).toMeasure
    let A := (Response.SAT.poissonMix Boundary.rate (physicalArmLaw Boundary.prior)).toMeasure
    have hA : Measure.map bareArmValue a = A := counted_readArm Boundary.prior Boundary.rate
    have he : coarseWindow 0 = Function.uncurry Response.SAT.report ∘ Prod.map bareArmValue bareArmValue := by
      funext p
      rfl
    change Measure.map (coarseWindow 0) (a.prod a) = _
    rw [he,← Measure.map_map Response.SAT.report_meas (bareArmValue_meas.prodMap bareArmValue_meas),
      ← Measure.map_prod_map _ _ bareArmValue_meas bareArmValue_meas,hA]
    exact physical_selected_field_stationary
  | succ d ih =>
    let q := (bareWindowLaw (d+1)).toMeasure
    let p : ProbabilityMeasure (FieldWindow (d+1) × FieldWindow (d+1)) := ⟨q.prod q,inferInstance⟩
    let a := (countedPoisson Boundary.rate p).toMeasure
    let q' := (bareWindowLaw d).toMeasure
    let p' : ProbabilityMeasure (FieldWindow d × FieldWindow d) := ⟨q'.prod q',inferInstance⟩
    let a' := (countedPoisson Boundary.rate p').toMeasure
    let f := Prod.map (coarseWindow d) (coarseWindow d)
    have hf : Measurable f := (coarseWindow_meas d).prodMap (coarseWindow_meas d)
    have hp : ProbabilityMeasure.map p f = p' := by
      apply Subtype.ext
      change Measure.map f (q.prod q) = q'.prod q'
      rw [← Measure.map_prod_map _ _ (coarseWindow_meas d) (coarseWindow_meas d),ih]
    have ha : Measure.map (rawRead f) a = a' := by rw [show _ = _ from countedPoisson_map Boundary.rate p hf,hp]
    let _ : MeasurableSpace (CountedReport (FieldWindow (d+1) × FieldWindow (d+1)) ×
      CountedReport (FieldWindow (d+1) × FieldWindow (d+1))) := fieldWindowSpace (d+2)
    let _ : MeasurableSpace (CountedReport (FieldWindow d × FieldWindow d) ×
      CountedReport (FieldWindow d × FieldWindow d)) := fieldWindowSpace (d+1)
    change Measure.map (Prod.map (rawRead f) (rawRead f)) (a.prod a) = a'.prod a'
    rw [← Measure.map_prod_map _ _ (rawRead_meas hf) (rawRead_meas hf),ha]

#print axioms counted_readArm
#print axioms coarseWindow_preserves_field
#print axioms bareWindowLaw_projective
end Response.SATModel.EnergyBridge
