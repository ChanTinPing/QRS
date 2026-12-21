module

public import TrueFourCycleFreshShortFieldDebtLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
noncomputable section

def offFreshShortSigma : ℝ := 1/(offDeepM:ℝ)-offDeepGamma

/-- A single extra moving-width factor from the actual signed
gradient is harmless in the *short* ledger. Do not substitute the
coarse N^-a gate error for the moving-width factor in the clock term. -/
theorem off_fresh_short_gradient_two_width_margin (γ v : ℝ)
    (hγ : γ ≤ offFreshShortSigma+offDeepEta/8) (hv : v≤offDeepEta/8) :
    γ+v-2*offDeepEta≤-offDeepEta ∧
      γ+offFreshShortSigma-offDeepEta≤-(offDeepEta/2) := by
  have hσ : offFreshShortSigma≤offDeepEta/8 := by
    norm_num [offFreshShortSigma,offDeepM,offDeepGamma,offDeepEta]
  have hEta : 0≤offDeepEta := by norm_num [offDeepEta]
  constructor <;> linarith only [hγ,hv,hσ,hEta]

end
end JSP960.TrueFourCycle
