module

public import SATReverseCoupledTrial
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

def charged (p : SAT.Input × SAT.Input) := Observation.logCost (SAT.like p)
theorem charged_meas : Measurable charged := SAT.like_meas.mul SAT.like_meas.log

theorem charged_int (A : VPost K ν) (B : CPost K κ) :
    Integrable charged (SAT.coupled (invLaw ν) (invLaw κ)) := by
  have hv := inv_cal (A.cal Vprior_meas K.v_meas Vprior_law)
  have hc := inv_cal (B.cal Cprior_meas K.c_meas Cprior_law)
  unfold σ₀ at hc
  rw [inv_scalar] at hc
  exact (SAT.fees_integrable (hv.safe (inv_safe Boundary.regular))
    (hc.safe Boundary.regular.avoid_safe)).1

def ledgerPrice (A : VPost K ν) (B : CPost K κ) (p : VCWorld) :=
  ∫ z, charged (ledger A B (p,z)) ∂lineKernel K p

theorem ledgerPrice_meas (A : VPost K ν) (B : CPost K κ) :
    Measurable (ledgerPrice A B) :=
  ((charged_meas.comp (ledger_law A B).measurable).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=lineKernel K)).measurable

theorem ledgerPrice_int (A : VPost K ν) (B : CPost K κ) :
    Integrable (ledgerPrice A B) (Vground.prod Cground) := by
  have hi := (ledger_law A B).integrable_comp_of_integrable (charged_int A B)
  have ha := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  exact ha.2.mono' (ledgerPrice_meas A B).aestronglyMeasurable
    (.of_forall fun _=>norm_integral_le_integral_norm _)

theorem ledgerPrice_eq (A : VPost K ν) (B : CPost K κ) :
    (∫ x,ledgerPrice A B x ∂Vground.prod Cground) = SAT.fee (invLaw ν) (invLaw κ) := by
  have hm := ledger_law A B
  have hi := hm.integrable_comp_of_integrable (charged_int A B)
  change _ = ∫ p,charged p ∂SAT.coupled (invLaw ν) (invLaw κ)
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable charged_meas.aestronglyMeasurable]
  exact (Measure.integral_compProd hi).symm

def edgeTrialPrice (A : VPost K ν) (B : CPost K κ) (x : Point) :=
  ledgerPrice A B (vp x,cp x)

theorem edgeTrialPrice_meas (A : VPost K ν) (B : CPost K κ) :
    Measurable (edgeTrialPrice A B) := (ledgerPrice_meas A B).comp split_socket.measurable
theorem edgeTrialPrice_int (A : VPost K ν) (B : CPost K κ) :
    Integrable (edgeTrialPrice A B) pointLaw :=
  split_socket.integrable_comp_of_integrable (ledgerPrice_int A B)
theorem edgeTrialPrice_eq (A : VPost K ν) (B : CPost K κ) :
    (∫ x,edgeTrialPrice A B x ∂pointLaw) = SAT.fee (invLaw ν) (invLaw κ) := by
  rw [←ledgerPrice_eq A B,←split_socket.map_eq,
    integral_map split_socket.measurable.aemeasurable (ledgerPrice_meas A B).aestronglyMeasurable]
  rfl

#print axioms edgeTrialPrice_int
#print axioms edgeTrialPrice_eq
end Response.SATModel.ReverseReport.Cavity
