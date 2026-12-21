module

public import SATReverseVariableTrialPrice
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

open SAT.Reflection

theorem armCost_real (m : ℕ) :
    (armCost m).toReal = poissonMass (max Boundary.rate 0) m :=
  ENNReal.toReal_ofReal (mass_nonneg (le_max_right _ _) _)

theorem vTrialPrice_inner (B : CPost K κ) (m : ℕ) :
    HasSum (fun n => (armCost n).toReal * ∫ x,vTrialPrice B x ∂pairLaw m n)
      (SAT.fee (stepLaw (invLaw κ) m) (batch Boundary.rate (invLaw κ))) := by
  let M := stepLaw (invLaw κ)
  let μ := batch Boundary.rate (invLaw κ)
  have hs (a : ℕ) := ((calibrated_opposite B).step a).safe (Boundary.regular.safe_branch a)
  have ht := ((calibrated_opposite B).batch_law Boundary.rate).safe
    (Boundary.regular.safe_arm Boundary.rate)
  have hi : Integrable charged ((M m).toMeasure.prod μ.toMeasure) :=
    (SAT.fees_integrable (hs m) ht).1
  change HasSum _ (∫ p,charged p ∂(M m).toMeasure.prod μ.toMeasure)
  rw [integral_prod_symm charged hi]
  refine (SAT.poisson_sum Boundary.rate M hi.integral_prod_right).congr_fun fun n => ?_
  rw [armCost_real,vTrialPrice_eq]
  change _ * (∫ p,charged p ∂(M m).toMeasure.prod (M n).toMeasure) = _
  rw [integral_prod_symm charged (SAT.fees_integrable (hs m) (hs n)).1]

theorem vTrialPrice_outer (B : CPost K κ) :
    HasSum (fun m => (armCost m).toReal * ∑' n, (armCost n).toReal *
      ∫ x,vTrialPrice B x ∂pairLaw m n)
      (SAT.fee (batch Boundary.rate (invLaw κ)) (batch Boundary.rate (invLaw κ))) := by
  let M := stepLaw (invLaw κ)
  let μ := batch Boundary.rate (invLaw κ)
  have hs (a : ℕ) := ((calibrated_opposite B).step a).safe (Boundary.regular.safe_branch a)
  have ht := ((calibrated_opposite B).batch_law Boundary.rate).safe
    (Boundary.regular.safe_arm Boundary.rate)
  have hi : Integrable charged (μ.toMeasure.prod μ.toMeasure) :=
    (SAT.fees_integrable ht ht).1
  change HasSum _ (∫ p,charged p ∂μ.toMeasure.prod μ.toMeasure)
  rw [integral_prod charged hi]
  refine (SAT.poisson_sum Boundary.rate M hi.integral_prod_left).congr_fun fun m => ?_
  rw [armCost_real,(vTrialPrice_inner B m).tsum_eq]
  change _ * (∫ p,charged p ∂(M m).toMeasure.prod μ.toMeasure) = _
  rw [integral_prod charged (SAT.fees_integrable (hs m) ht).1]

#print axioms vTrialPrice_inner
#print axioms vTrialPrice_outer
end Response.SATModel.ReverseReport.Cavity
