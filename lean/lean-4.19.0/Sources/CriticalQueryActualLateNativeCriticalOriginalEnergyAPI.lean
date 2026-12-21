module

public import CriticalQueryActualLateNativeCriticalJointHost
@[expose] public section

/-! Endpoints of the complete critical-window comparison using one actual
terminal-energy input. The terminal graph can itself be retained as an
observed coordinate; it is never replaced by a static whole-graph model. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.BookPrivateCavity
open scoped Classical Topology
noncomputable section

/-- The only terminal estimate needed by all three original-process
comparison endpoints: a vanishing upper tail for the empirical squared
degree deviation at the exact quantitative cutoff. -/
abbrev nativeActualTerminalEnergySmall : Prop :=
  Tendsto (fun n : ℕ => prob (nativeRankSampleLaw n)
    (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0)

theorem native_0795_uniform_deletion_critical_event_given_energy (t : ℝ)
    (hU : nativeActualTerminalEnergySmall) :
    ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedActual n g t) E -
       nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedReference n g t) E|≤ε := by
  intro ε hε
  filter_upwards [native_0795_uniform_deletion_critical_event_bound t (ε/2) (by positivity),
    hU.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hT hE
  intro E
  refine (hT E).trans ?_
  rw [native_literal_energy_failure_exact]
  linarith only [hE]

/-- Comparison with the actual complete terminal graph retained as
an observed coordinate in both samples. -/
def nativeTunedJointWithTerminalGraph (n : ℕ) (t : ℝ) (ref : Bool) :
    FiniteLaw (Finset (Fin n×Fin n) × NativeQueryCanvas n) :=
  mapLaw (nativeTunedJointWithHost n t ref)
    (Prod.map (nativeFullTerminalPairs n) (id : NativeQueryCanvas n→NativeQueryCanvas n))

theorem native_0795_joint_terminal_graph_critical_tv_given_energy (t : ℝ)
    (hU : nativeActualTerminalEnergySmall) :
    Tendsto (fun n=>halfMassL1 (nativeTunedJointWithTerminalGraph n t false)
      (nativeTunedJointWithTerminalGraph n t true)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [native_0795_joint_terminal_graph_critical_tv_energy_bound t (ε/4) (by positivity),
    hU.eventually (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity))] with n hT hE
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (halfMassL1_nonneg _ _)]
  change halfMassL1 (nativeTunedJointWithTerminalGraph n t false)
    (nativeTunedJointWithTerminalGraph n t true) ≤
    prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+ε/4 at hT
  linarith only [hT,hE,hε]

#print axioms native_0795_uniform_deletion_critical_event_given_energy
#print axioms native_0795_joint_terminal_graph_critical_tv_given_energy
end
end JSP960.CriticalQuery.FixedSample

