module

public import SATEnergyActualDepthZeroFibre
public import SATEnergyActualClauseDepthZeroFibre
public import SATEnergyParameterizedReadMean
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! Evaluate the true normalized native bit fibre against actual downstream
bounded child tests. The variable factors are **clause-pair** tests; at a
clause they are individual variable-half tests. -/
noncomputable section
open scoped Classical ENNReal MeasureTheory BigOperators
open MeasureTheory ProbabilityTheory Filter Finset Set
namespace Response.SATModel.EnergyBridge

theorem finiteReadMean_eq_integral_cond {Ω C : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (read : Ω→C) (f : Ω→ℝ) (a : C) :
    finiteReadMean μ read f a = ∫ x,f x ∂ProbabilityTheory.cond μ (read ⁻¹' {a}) := by
  unfold finiteReadMean ProbabilityTheory.cond
  rw [integral_smul_measure]
  simp only [smul_eq_mul,measureReal_def,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem variableActualDepthZeroWord_conditioned_product :
    ∀ᵐ p ∂wholeStarLaw, ∀ᵐ r ∂halfFullKernel (gatherStar p),
      ∀ (f : PhysicalClauseIndex (gatherStar p)→(MarkedPath×MarkedPath)→ℝ),
        (∀ c,Measurable (f c)) →
        let q := gatherStar p
        let b := groupedWarningBits q (decodeActualClauseReports q r)
        finiteReadMean (halfFullKernel q) (fun u=>actualVariableSignedWord 0 (p,u))
          (fun u=>∏ c,f c (decodeActualClauseReports q u c)) (actualVariableSignedWord 0 (p,r)) =
        ∏ c,∫ u,f c u ∂ProbabilityTheory.cond (rawOneClauseHistory q c) (clauseBitEvent (b c)) := by
  filter_upwards [variableActualDepthZeroWord_conditioned_children] with p hp
  filter_upwards [hp] with r hr
  intro f hf q b
  let W := (fun u=>actualVariableSignedWord 0 (p,u)) ⁻¹' {actualVariableSignedWord 0 (p,r)}
  let K := ProbabilityTheory.cond (halfFullKernel q) W
  let D := decodeActualClauseReports q
  let F : (PhysicalClauseIndex q→MarkedPath×MarkedPath)→ℝ := fun w=>∏ c,f c (w c)
  have hD : Measurable D := decodeActualClauseReports_measurable q
  have hF : Measurable F := Finset.measurable_prod Finset.univ (fun c _=>(hf c).comp (measurable_pi_apply c))
  rw [finiteReadMean_eq_integral_cond]
  change (∫ u,F (D u) ∂K)=_
  rw [← integral_map hD.aemeasurable hF.aestronglyMeasurable]
  change (∫ u,F u ∂Measure.map (decodeActualClauseReports q) K)=_
  rw [hr]
  exact integral_fintype_prod_eq_prod f

theorem actualClauseDepthZeroWord_conditioned_product :
    ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,
      ∀ (sgn : Fin 3→Bool) (f₁ f₂ f₃ : MarkedPath→ℝ),
      let b := clauseLocalWarnings r
      finiteReadMean (clauseLegalMeasure p) (fun u=>actualClauseSignedWord 0 ((p,u),sgn))
        (fun u=>f₁ u.1*(f₂ u.2.1*f₃ u.2.2)) (actualClauseSignedWord 0 ((p,r),sgn)) =
      (∫ u,f₁ u ∂ProbabilityTheory.cond (halfFullKernel p.1) (variableBitEvent b.1)) *
        ((∫ u,f₂ u ∂ProbabilityTheory.cond (halfFullKernel p.2.1) (variableBitEvent b.2.1)) *
        (∫ u,f₃ u ∂ProbabilityTheory.cond (halfFullKernel p.2.2) (variableBitEvent b.2.2))) := by
  filter_upwards [actualClauseDepthZeroWord_conditioned_children] with p hp
  filter_upwards [hp] with r hr
  intro sgn f₁ f₂ f₃ b
  rw [finiteReadMean_eq_integral_cond,hr sgn,integral_prod_mul f₁ (fun z : MarkedPath × MarkedPath => f₂ z.1 * f₃ z.2), integral_prod_mul f₂ f₃]

#print axioms variableActualDepthZeroWord_conditioned_product
#print axioms actualClauseDepthZeroWord_conditioned_product
end Response.SATModel.EnergyBridge
