module

public import SATEnergyInvoicePositive
public import SATEnergyPointRow
public import SATEnergyVariableWitness
public import SATEnergyFixedWindowFresh
public import SATReverseClauseWitness
public import SATReverseVertexEstimate
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


set_option maxHeartbeats 1400000

theorem star_both : Budget.BothPoints := by
  intro ε he M
  obtain ⟨C,hC,hs⟩ := control_sizes ε he M
  refine ⟨C,hC,?_⟩
  intro d Γ h K ν κ A B
  constructor
  · intro m n
    filter_upwards [ae_vGood B m n,v_live d m n,v_actual m n] with x hx hr ha
    have row := point_row h socket_balance.2 A B hs false (armTicket m n)
      (pulseRow x) (pulseRow_meas x)
      (fun r => (actualVariableSignedWord d (pairStar x,r)).2) (rowFlags x) hr
      (vTrial B x hx) (vMask m n) ha hx.pos (rowFlags_congr x) (rowFlags_word d x)
      (fun _ _ => rfl) (rowFlags_reply B x hx) (rowFlags_fee A B x hx)
    have his (r : MarkedPath) := rowFlags_sum x r (Budget.toll h.fixed A B C true)
    rw [vTrialPrice_actual B x hx]
    simp_rw [←his]
    exact row
  · have hc : ∀ᵐ x ∂groundC, cGood A x := ae_cGood A
    filter_upwards [hc,c_live d,c_actual] with x hx hr ha
    obtain ⟨hz,hw,ht,hrd,hbit⟩ := clause_witness A B x hx
    rw [cTrialPrice_actual A x hx]
    exact point_row h socket_balance.2 A B hs true clauseStamp rowC rowC_meas
      (fun r => (actualClauseSignedWord d (insideC x r)).2)
      (fun r k => cFlag k (insideC x r)) hr (cTrial A x hx) cMask ha hx.pos hz hw ht hrd hbit

#print axioms star_both
end Response.SATModel.ReverseReport.Cavity
