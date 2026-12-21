module

public import SATReverseOracleTilt
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ}

theorem tilt_change {A B J : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace J]
    {μ : Measure A} {ν : Measure B}
    {x : A→ℝ} {y : B→ℝ} {f : A→J} {g : B→J}
    (hx : Measurable x) (hy : Measurable y) (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ a, 0 ≤ x a) (hq : ∀ b, 0 ≤ y b)
    (he : ∀ H : J→ℝ≥0∞,Measurable H →
      (∫⁻ a,ENNReal.ofReal (x a)*H (f a) ∂μ) = ∫⁻ b,ENNReal.ofReal (y b)*H (g b) ∂ν)
    {G : J→ℝ} (hG : Measurable G) :
    (∫ a,x a * G (f a) ∂μ) = ∫ b,y b * G (g b) ∂ν := by
  have h : (μ.withDensity (fun a=>ENNReal.ofReal (x a))).map f =
      (ν.withDensity (fun b=>ENNReal.ofReal (y b))).map g := by
    ext T hT
    have hh := (show Measurable (fun _ : J=>(1:ℝ≥0∞)) from measurable_const).indicator hT
    have hw := he _ hh
    erw [← lintegral_withDensity_eq_lintegral_mul _ hx.ennreal_ofReal (hh.comp hf),
      ← lintegral_withDensity_eq_lintegral_mul _ hy.ennreal_ofReal (hh.comp hg),
      ← lintegral_map hh hf,← lintegral_map hh hg,
      lintegral_indicator hT,lintegral_indicator hT] at hw
    simpa only [lintegral_const,Measure.restrict_apply,MeasurableSet.univ,univ_inter,one_mul] using hw
  have hu := congrArg (fun m : Measure J=>∫ j,G j ∂m) h
  rw [integral_map hf.aemeasurable hG.aestronglyMeasurable,
    integral_map hg.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hx.ennreal_ofReal (.of_forall fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hy.ennreal_ofReal (.of_forall fun _=>ENNReal.ofReal_lt_top)] at hu
  simpa only [ENNReal.toReal_ofReal (hp _),ENNReal.toReal_ofReal (hq _),smul_eq_mul] using hu

theorem tilt_real (i : Fin 3) (G : Surface d→ℝ) :
    (∫ w,keepTilt d (ink d w i)*G (face i (ink d w)) ∂actualClauseSignedWordBase) =
    ∫ z,residual d z.1 * G (plate d z.1 z.2) ∂clauseCavityRecordLaw.prod signPair := by
  have hx : Measurable (fun w=>keepTilt d (ink d w i)) :=
    (measurable_of_countable (fun r : Triple d=>keepTilt d (r i))).comp (ink_meas d)
  have hf := (measurable_of_countable (face (d:=d) i)).comp (ink_meas d)
  have hy : Measurable (fun z : ClauseRecord × Bool × Bool=>residual d z.1) := (residual_meas d).comp measurable_fst
  refine tilt_change hx hy hf (plate_meas d) (fun _=>(keepTilt_bound _).1)
    (fun _=>(residual_range d _).1) ?_ (measurable_of_countable G)
  intro H hH
  erw [actual_tilt i H,lintegral_prod _
    (hy.ennreal_ofReal.mul (hH.comp (plate_meas d))).aemeasurable]
  refine lintegral_congr fun c=>?_
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

#print axioms tilt_real
end Response.SATModel.ReverseReport.Cavity
