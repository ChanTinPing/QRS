module

public import SATEnergyScalarPoissonBias
@[expose] public section

/-!
# The two Poisson dilution means use only the actual SAT priors

The first mean is exp(-lambda*m1^2), the independent complementary
mean exp(-lambda*m2^2). They are for the true pair-stay arm, with one
scalar law per child, not a new prior.
-/
noncomputable section
open MeasureTheory Response.ER Response.SAT Response.SATModel
namespace Response.SATModel.EnergyBridge

theorem stayMoment_eq_pairMoment (ρ : Law) (j : ℕ) :
    moment (pushScalar avoid_cont ρ ρ) j = Response.SATSign.pairMoment ρ j := by
  have hm : (pushScalar avoid_cont ρ ρ).toMeasure =
    (independent ρ ρ).map (Function.uncurry Response.SAT.avoid) := rfl
  have hc : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  unfold moment Response.SATSign.pairMoment
  rw [hm,integral_map avoid_cont.measurable.aemeasurable hc.aestronglyMeasurable]
  rfl

theorem stayMoment_one (ρ : Law) :
    moment (pushScalar avoid_cont ρ ρ) 1 = 1-(moment ρ 1)^2 := by
  rw [stayMoment_eq_pairMoment,Response.SATSign.pairMoment_formula]
  have h0 : Response.SATSign.lawMoment ρ 0=1 := by simp [Response.SATSign.lawMoment]
  norm_num [Finset.sum_range_succ,h0,Response.SATSign.lawMoment,moment]; ring

theorem stayMoment_two (ρ : Law) :
    moment (pushScalar avoid_cont ρ ρ) 2 = 1-2*(moment ρ 1)^2+(moment ρ 2)^2 := by
  rw [stayMoment_eq_pairMoment,Response.SATSign.pairMoment_formula]
  have h0 : Response.SATSign.lawMoment ρ 0=1 := by simp [Response.SATSign.lawMoment]
  norm_num [Finset.sum_range_succ,h0,Response.SATSign.lawMoment,moment]; ring

theorem actualArmMoment_one {d : ℝ} (hd : 0≤d) (ρ : Law) :
    moment (armPrior d ρ) 1 = Real.exp (-d*(moment ρ 1)^2) := by
  rw [← compoundFactor_realArm d ρ,compoundFactor_moment hd,stayMoment_one]
  congr 1
  ring

theorem actualComplementMoment_one {d : ℝ} (hd : 0≤d) (ρ : Law)
    (h : moment (pushScalar avoid_cont ρ ρ) 1<1) :
    moment (compoundFactorLaw (d*(1-moment (pushScalar avoid_cont ρ ρ) 1))
      (scalarComplementBias (pushScalar avoid_cont ρ ρ) h)) 1 =
        Real.exp (-d*(moment ρ 2)^2) := by
  rw [complementary_compound_first hd _ h,stayMoment_one,stayMoment_two]
  congr 1
  ring

#print axioms actualArmMoment_one
#print axioms actualComplementMoment_one
end Response.SATModel.EnergyBridge
