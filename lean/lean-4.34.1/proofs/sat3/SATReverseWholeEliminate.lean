module

public import SATReversePriceInsertion
public import SATReverseBareClauseCost
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


theorem transfer_variable (K : HalfReader d) {ε : ℝ} (hε : 0<ε)
    (he : scaledV variableTest K ≤ paidV variableTest K + ENNReal.ofReal ε) :
    variablePayment bareRound wholeBareLaw (realVariableGap K) ≤
      clausePayment bareRound wholeBareLaw (realClauseGap K) + ε := by
  have h := he.trans (add_le_add (paidV_le K) le_rfl)
  have hp := clausePayment_nonneg (realClauseGap K) (fun _=>gap_range _)
  rw [scaledV_eq,← ENNReal.ofReal_add hp hε.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp hε.le)).mp h

def slope : ℝ := (100/3)*(1+Boundary.rate)

theorem slope_pos : 0<slope := by
  have hp := rate_nonneg_actual
  unfold slope
  positivity

theorem CountableFixed.eliminate_reverse {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ),
      ∃ K : HalfReader n, BitBlind K ∧
        (∀ s,payAt (h.reply s) (canonical K s) ≤ ENNReal.ofReal ε) ∧
        scaledV variableTest K ≤ ENNReal.ofReal (slope*ε) ∧
        scaledC (fun _=>1) K ≤ ENNReal.ofReal ((2*slope+1)*ε) := by
  filter_upwards [CountableFixed.forward_recursion hε] with n hn
  intro Δ h
  obtain ⟨K,hk,ha,hv,hc,hu⟩ := hn Δ h
  have hq := weighted_eliminate _ _ (measure_gapV K) (fun _=>gap_range _) _ _
    (transfer_variable K hε hv) (transfer_clause K hε hc)
  have hv' : scaledV variableTest K ≤ ENNReal.ofReal (slope * ε) := by
    rw [scaledV_eq]
    exact ENNReal.ofReal_le_ofReal (hq.trans_eq (by unfold slope; ring))
  have hk' := mul_nonneg slope_pos.le hε.le
  refine ⟨K,hk,ha,hv',hu.trans ((add_le_add ((unweightedC_le K).trans
    (add_le_add hv' hv')) le_rfl).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_add hk' hk',← ENNReal.ofReal_add (add_nonneg hk' hk') hε.le]
  congr 1
  ring

#print axioms CountableFixed.eliminate_reverse
end Response.SATModel.ReverseReport
