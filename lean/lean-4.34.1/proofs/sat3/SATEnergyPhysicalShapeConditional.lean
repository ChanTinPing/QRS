module

public import SATEnergyShapeConditionalStep
@[expose] public section

/-! Actual conditional law of the real frontier given the literal
finite signed bare shape. Fibres, including impossible shapes, share
one uniform scaled restriction identity. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER
namespace Response.SATModel.EnergyBridge

theorem reportFibre_prod {X Y A B : Type}
    (f : X → A) (g : Y → B) (p : A×B) :
    reportFibre (Prod.map f g) p = reportFibre f p.1 ×ˢ reportFibre g p.2 := by
  ext x
  simp [reportFibre,Prod.ext_iff]

def actualShapeMass (d : ℕ) (s : BareShape d) : ℝ≥0∞ :=
  (bareWindowLaw d).toMeasure (reportFibre (readBareShape d) s)

theorem actualShapeMass_ne_top (d : ℕ) (s : BareShape d) : actualShapeMass d s≠∞ :=
  (measure_ne_top (bareWindowLaw d).toMeasure _)

theorem physical_bare_shape_restriction (d : ℕ) (s : BareShape d) :
    (bareWindowLaw d).toMeasure.restrict (reportFibre (readBareShape d) s) =
      actualShapeMass d s • fixedShapeConditional d s := by
  induction d with
  | zero =>
    have hS : reportFibre (readBareShape 0) s=Set.univ := by
      ext x
      cases s
      simp [reportFibre,readBareShape]
    have hC : fixedShapeConditional 0 s = Response.SATModel.Boundary.prior.toMeasure := by
      change Measure.map (fun x : Unit → UnitInterval => x ())
        (Measure.pi (fun _ : Unit => Response.SATModel.Boundary.prior.toMeasure))=_
      rw [Measure.pi_map_eval]
      simp
    rw [actualShapeMass,hS,hC,Measure.restrict_univ,measure_univ,one_smul]
    rfl
  | succ d ih =>
    let W := FieldWindow d
    let Q := (bareWindowLaw d).toMeasure
    let P : ProbabilityMeasure (W×W) := ⟨Q.prod Q,inferInstance⟩
    let a := (countedPoisson Response.SATModel.Boundary.rate P).toMeasure
    let f := Prod.map (readBareShape d) (readBareShape d)
    let wg := fun p : ShapesAt d => actualShapeMass d p.1*actualShapeMass d p.2
    have hProd (p : ShapesAt d) : P.toMeasure.restrict (reportFibre f p) = wg p • fixedClauseLaw d p := by
      change (Q.prod Q).restrict (reportFibre (Prod.map _ _) p)=_
      rw [reportFibre_prod,← Measure.prod_restrict]
      change ((bareWindowLaw d).toMeasure.restrict _).prod ((bareWindowLaw d).toMeasure.restrict _)=_
      rw [ih p.1,ih p.2,Measure.prod_smul_left,Measure.prod_smul_right,← mul_smul]
      rfl
    let w := fun t : CountedReport (ShapesAt d) =>
        ENNReal.ofReal (poissonMass (max Response.SATModel.Boundary.rate 0) t.1) *
        (∏ i : Fin t.1,wg (t.2 i))
    have hArm (t : CountedReport (ShapesAt d)) :
        a.restrict (reportFibre (rawRead f) t) = w t • fixedArmLaw d t := by
      rw [show a=(countedPoisson Response.SATModel.Boundary.rate P).toMeasure from rfl,
        countedPoisson_restrict_rawRead _ P ((readBareShape_measurable d).prodMap (readBareShape_measurable d)) t]
      change ENNReal.ofReal (poissonMass (max Response.SATModel.Boundary.rate 0) t.1) •
        Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → W×W) t.1)
          (Measure.pi (fun i : Fin t.1 => P.toMeasure.restrict (reportFibre f (t.2 i)))) = _
      simp_rw [hProd]
      rw [measure_pi_scaled (fun i => fixedClauseLaw d (t.2 i)) (fun i => wg (t.2 i))
        (fun i => ENNReal.mul_ne_top (actualShapeMass_ne_top _ _) (actualShapeMass_ne_top _ _)),
        Measure.map_smul _ (measurable_sigma_mk_of t.1).aemeasurable,← mul_smul]
      rfl
    have hR : (bareWindowLaw (d+1)).toMeasure.restrict (reportFibre (readBareShape (d+1)) s) =
        (w s.1*w s.2) • fixedShapeConditional (d+1) s := by
      change (a.prod a).restrict (reportFibre (Prod.map (rawRead f) (rawRead f)) s)=_
      rw [reportFibre_prod,← Measure.prod_restrict,hArm s.1,hArm s.2,
        Measure.prod_smul_left,Measure.prod_smul_right,← mul_smul,← fixedShapeConditional_step]
    rw [hR]
    have hm : w s.1*w s.2=actualShapeMass (d+1) s := by
      have hq := congrArg (fun μ : Measure (FieldWindow (d+1)) => μ Set.univ) hR
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,_root_.smul_apply,
        show fixedShapeConditional (d+1) s Set.univ=1 from
          (fixedShapeConditional_probability (d+1) s).measure_univ,smul_eq_mul,mul_one] at hq
      exact hq.symm
    rw [hm]

#print axioms physical_bare_shape_restriction
end Response.SATModel.EnergyBridge
