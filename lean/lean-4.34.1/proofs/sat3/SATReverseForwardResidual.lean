module

public import SATReverseActualTestWeights
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem CountableFixed.forward_recursion {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ),
      ∃ K : HalfReader n, BitBlind K ∧
        (∀ s,payAt (h.reply s) (canonical K s) ≤ ENNReal.ofReal ε) ∧
        scaledV variableTest K ≤ paidV variableTest K + ENNReal.ofReal ε ∧
        scaledC clauseTest K ≤ paidC clauseTest K + ENNReal.ofReal ε ∧
        scaledC (fun _=>1) K ≤ paidC (fun _=>1) K + ENNReal.ofReal ε := by
  obtain ⟨α,hα,hv⟩ := shiftV variableTest_meas vTest_integrable hε
  obtain ⟨β,hβ,hc⟩ := shiftC clauseTest_meas cTest_integrable hε
  obtain ⟨γ,hγ,hu⟩ := shiftC (W:=fun _=>1) measurable_const (integrable_const 1) hε
  let δ := min (min α β) (min γ (ENNReal.ofReal ε))
  have hd : 0 < δ := lt_min (lt_min hα hβ) (lt_min hγ (ENNReal.ofReal_pos.mpr hε))
  filter_upwards [CountableFixed.small_errors hd,hv,hc,hu] with n h₁ h₂ h₃ h₄ Δ h
  obtain ⟨K,hK,hb⟩ := h₁ Δ h
  have hs := le_min_iff.mp (le_rfl : δ ≤ min (min α β) (min γ (ENNReal.ofReal ε)))
  have hl := le_min_iff.mp hs.1
  have hr := le_min_iff.mp hs.2
  exact ⟨K,hK,fun s=>(hb s).1.trans hr.2,h₂ K ((hb false).2.trans hl.1),
    h₃ K ((hb true).2.trans hl.2),h₄ K ((hb true).2.trans hr.1)⟩

#print axioms CountableFixed.forward_recursion
end Response.SATModel.ReverseReport
