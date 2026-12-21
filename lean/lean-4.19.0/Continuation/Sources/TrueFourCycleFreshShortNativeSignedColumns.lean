module

public import TrueFourCycleFreshShortPhysicalColumns
public import TrueFourCycleIndependentOffSameCutStoppedGate
public import TerminalDegreeLateEnergyThinPredictorSemigroup
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology Classical
noncomputable section

/-- Column bound for the exact signed frozen-resource exponential
on the very same actual prefix that paid the short wheel and tip. -/
theorem off_fresh_short_native_signed_columns {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let D := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon D
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T, Eligible G τ := fun _ h=> (Finset.mem_filter.mp h).2
      ∀ t∈Set.Icc 0 S, ∀ e : CutEdge G,
        columnAbs (fun e f =>
          (exp ℝ ((-t) • physicalTransition G T hw D)) (Pi.single f 1) e) e ≤
          (N:ℝ)^v := by
  have h := degree_gate_portable_actual_prefix_semigroup
    (η:=offDeepEta) (a:=offDeepA) (v:=v)
    (by norm_num [offDeepA]) hv (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
    (by norm_num [offDeepA,offDeepEta]) offDeepJ (by norm_num [offDeepJ])
    (by norm_num [offDeepEta,offDeepJ])
  filter_upwards [h] with N hN
  intro i G hGood D S T hw t ht e
  apply off_fresh_short_actual_exp_column
  exact hN i hGood.1.1.1 G hGood.1.1 hGood.2 e t ht

end
end JSP960.TrueFourCycle
