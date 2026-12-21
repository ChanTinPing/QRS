module

public import CriticalQueryActualLateNativeCriticalLiteralScore
public import TerminalDegreeLateEnergyCriticalTail
@[expose] public section

/-! The entire critical adjacency theorem reduces to the early
physical-prefix predictor tail. Late capping, transfer, and the
labelled-query comparison are already proved. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference
open JSP960.RemovalProcess JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_0795_annealed_critical_tv_given_prefix_tail (t : ℝ) {a : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^((3:ℝ)/2+1/40960)/4))
       atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) :=
  native_0795_annealed_critical_tv_given_only_energy t
    (native_tuned_0795_energy_bad_from_high_prob_prefix ha haγ base hEarly)

theorem native_0795_uniform_deletion_critical_given_prefix_tail (t : ℝ) {a : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^((3:ℝ)/2+1/40960)/4))
       atTop (𝓝 0)) :
    ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedActual n g t) E -
       nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedReference n g t) E|≤ε := by
  intro ε hε
  have hH := native_tuned_0795_energy_bad_from_high_prob_prefix ha haγ base hEarly
  filter_upwards [native_0795_uniform_deletion_critical_event_bound t (ε/2) (by positivity),
    hH.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hQ hH
  intro E
  refine (hQ E).trans ?_
  rw [native_literal_energy_failure_exact]
  linarith only [hH]

#print axioms native_0795_annealed_critical_tv_given_prefix_tail
#print axioms native_0795_uniform_deletion_critical_given_prefix_tail
end
end JSP960.CriticalQuery.FixedSample

