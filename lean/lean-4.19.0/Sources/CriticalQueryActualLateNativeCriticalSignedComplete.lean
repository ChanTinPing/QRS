module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRawEndpoint
public import CriticalQueryActualLateNativeCriticalOriginalEnergyAPI
@[expose] public section

/-! Exact labelled critical adjacency from uniform live-triangle deletion.
The size is tuned to the observed terminal edge density; the reference
is direct ER on that size, conditioned triangle-free. No assertion about
deterministic centering or a static whole-graph model is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference
open JSP960.RemovalProcess JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_0795_actual_terminal_energy_small : nativeActualTerminalEnergySmall :=
  degree_gate_proved_actual_tuned_energy (a:=canonicalBFLError) (v:=canonicalBFLGamma/2000000)
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLGamma,canonicalBFLM])
    ⟨0,1,2,by decide,by decide⟩

/-- Total variation for full labelled sampled graphs at the actual
host-adaptive critical size. Both laws record the same sample size. -/
theorem native_0795_annealed_critical_tv (t : ℝ) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) :=
  native_0795_annealed_critical_tv_given_only_energy t native_0795_actual_terminal_energy_small

/-- The conditional sample-law distance itself tends to zero in
probability over the real terminal graph. -/
theorem native_0795_quenched_critical_tv (t ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedConditionalTVBad t ε n))
       atTop (𝓝 0) :=
  native_0795_quenched_critical_tv_given_energy t ε hε native_0795_actual_terminal_energy_small

/-- The actual terminal graph may be observed alongside the sample
in both experiments. Only the sampled adjacency is replaced. -/
theorem native_0795_joint_terminal_graph_critical_tv (t : ℝ) :
    Tendsto (fun n=>halfMassL1 (nativeTunedJointWithTerminalGraph n t false)
      (nativeTunedJointWithTerminalGraph n t true)) atTop (𝓝 0) :=
  native_0795_joint_terminal_graph_critical_tv_given_energy t native_0795_actual_terminal_energy_small

/-- Original uniform-deletion formulation, uniform over all labelled
adjacency events at the density-tuned critical size. -/
theorem native_0795_uniform_deletion_critical (t : ℝ) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedActual n g t) E -
       nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedReference n g t) E|≤ε :=
  native_0795_uniform_deletion_critical_event_given_energy t native_0795_actual_terminal_energy_small

#print axioms native_0795_actual_terminal_energy_small
#print axioms native_0795_annealed_critical_tv
#print axioms native_0795_quenched_critical_tv
#print axioms native_0795_joint_terminal_graph_critical_tv
#print axioms native_0795_uniform_deletion_critical
end
end JSP960.CriticalQuery.FixedSample

