module

public import TerminalDegreeLateEnergyTransfer
public import CriticalQueryActualLateNativeAnnealedAdjacency
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

theorem native_tuned_0795_energy_bad_from_prefix {a : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreePrefixEnergy a base n/(n:ℝ)^((3:ℝ)/2+1/40960))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0) := by
  have hδ : 57*sharedCutEta<(1:ℝ)/40960 := by norm_num [sharedCutEta]
  have h := native_actual_terminal_degree_energy_from_prefix ha haγ hδ base hEarly
  convert h using 1
  funext n
  apply congrArg (prob (nativeRankSampleLaw n))
  funext z
  apply Bool.eq_iff_iff.mpr
  have hE : (√(n:ℝ))^(3+nativeCriticalEnergyTolerance (159/200)/4)=(n:ℝ)^((3:ℝ)/2+1/40960) := by
    have hn0 : 0≤(n:ℝ) := by positivity
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0]
    congr 1
    norm_num [nativeCriticalEnergyTolerance,min_def]
  rw [nativeTunedEnergyBad,t4ClassicalBit_iff,decide_eq_true_eq,hE]

#print axioms native_tuned_0795_energy_bad_from_prefix
end
end JSP960.TerminalDegreeAdaptive
