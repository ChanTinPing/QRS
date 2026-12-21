module

public import Response.SATModel.Boundary
public import Mathlib.MeasureTheory.Constructions.Pi
public import SATEnergyMeasuredPoisson
@[expose] public section

/-!
# The bare signed Poisson field law is the law of the physical lists

Here the only randomness is the independently generated bare children.
Each arm is the ordered product of the no-hit factors, before the two
arms are conditioned on compatibility for the actual marks. The law is
exactly the scalar prior already used by the selected AV boundary.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Response.ER Response.SATModel

def physicalArm {k : ℕ} (a : Fin k → Response.SAT.Input) : UnitInterval :=
  ⟨Response.SAT.arm a, Response.SAT.arm_mem a⟩

theorem physicalArm_meas {k : ℕ} : Measurable (physicalArm (k := k)) :=
  Response.SAT.arm_cts.measurable.subtype_mk

theorem physicalArm_succ {k : ℕ} (a : Fin (k+1) → Response.SAT.Input) :
    physicalArm a = Response.SAT.mult (physicalArm (Fin.removeNth 0 a))
      (Response.SAT.avoid (a 0).1 (a 0).2) := by
  apply Subtype.ext
  change (∏ i,Response.SAT.stay (a i)) =
    (∏ j,Response.SAT.stay (a ((0 : Fin (k+1)).succAbove j)))*Response.SAT.stay (a 0)
  rw [Fin.prod_univ_succAbove _ 0,mul_comm]

theorem physicalArm_prior_fixed (ρ : Law) (k : ℕ) :
    Measure.map physicalArm (piReport (Response.SAT.independent ρ ρ) k) =
      (Response.SAT.priorBranch ρ k).toMeasure := by
  induction k with
  | zero =>
    have he : piReport (Response.SAT.independent ρ ρ) 0 =
        Measure.dirac (fun _ => (Response.SAT.fullValue,Response.SAT.fullValue)) :=
      Measure.pi_of_empty _ _
    rw [he,Measure.map_dirac' physicalArm_meas]
    rfl
  | succ k ih =>
    let μ := Response.SAT.independent ρ ρ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Response.SAT.Input) 0
    let s := fun y : Response.SAT.Input × (Fin k → Response.SAT.Input) =>
      (physicalArm y.2,Response.SAT.avoid y.1.1 y.1.2)
    have h₁ : Measure.map e (piReport μ (k+1)) = μ.prod (piReport μ k) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).map_eq
    have h₂ : Measurable s := (physicalArm_meas.comp measurable_snd).prodMk
      (Response.SAT.avoid_cont.measurable.comp measurable_fst)
    have h₃ : Measurable (Function.uncurry Response.SAT.mult ∘ s) :=
      Response.SAT.mult_cont.measurable.comp h₂
    have h₄ : (physicalArm (k := k+1)) =
        (Function.uncurry Response.SAT.mult ∘ s) ∘ e :=
      funext physicalArm_succ
    have h₅ : Measure.map s (μ.prod (piReport μ k)) =
        ((Response.SAT.priorBranch ρ k).toMeasure).prod
          ((Response.SAT.pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure) := by
      have hswap : Measure.map (Prod.swap : Response.SAT.Input × (Fin k → Response.SAT.Input) → _) 
          (μ.prod (piReport μ k)) = (piReport μ k).prod μ := Measure.measurePreserving_swap.map_eq
      have hsp : s = Prod.map physicalArm (Function.uncurry Response.SAT.avoid) ∘ Prod.swap := rfl
      rw [hsp,← Measure.map_map (physicalArm_meas.prodMap Response.SAT.avoid_cont.measurable)
        measurable_swap,hswap,← Measure.map_prod_map _ _ physicalArm_meas Response.SAT.avoid_cont.measurable]
      change (Measure.map physicalArm (piReport μ k)).prod (Measure.map
        (Function.uncurry Response.SAT.avoid) μ) = _
      rw [ih]
      rfl
    change Measure.map (physicalArm (k := k+1)) (piReport μ (k+1)) = _
    rw [h₄,← Measure.map_map h₃ e.measurable,h₁,← Measure.map_map Response.SAT.mult_cont.measurable h₂,h₅]
    rfl

def physicalArmLaw (ρ : Law) (k : ℕ) : Law :=
  ProbabilityMeasure.map ⟨piReport (Response.SAT.independent ρ ρ) k, inferInstance⟩ physicalArm

theorem physicalArmLaw_eq (ρ : Law) (k : ℕ) : physicalArmLaw ρ k = Response.SAT.priorBranch ρ k := by
  apply Subtype.ext
  exact physicalArm_prior_fixed ρ k

theorem physicalArm_prior_Poisson (ρ : Law) (d : ℝ) :
    Response.SAT.poissonMix d (physicalArmLaw ρ) = Response.SAT.armPrior d ρ := by
  exact congrArg (Response.SAT.poissonMix d) (funext (physicalArmLaw_eq ρ))

theorem physical_selected_field_stationary :
    (Response.SAT.independent (Response.SAT.poissonMix Boundary.rate (physicalArmLaw Boundary.prior))
      (Response.SAT.poissonMix Boundary.rate (physicalArmLaw Boundary.prior))).map
        (Function.uncurry Response.SAT.report) = Boundary.prior.toMeasure := by
  simp_rw [physicalArm_prior_Poisson]
  exact congrArg (fun (p : Law) => p.toMeasure) Boundary.stationary

#print axioms physicalArm_prior_fixed
#print axioms physicalArm_prior_Poisson
#print axioms physical_selected_field_stationary
end Response.SATModel.EnergyBridge
