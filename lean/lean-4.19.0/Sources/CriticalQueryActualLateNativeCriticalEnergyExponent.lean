module

public import CriticalQueryActualLateNativeCriticalAnnealedComplete
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open Predictable Poissonization FIFO Reference JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology
noncomputable section

theorem native_critical_energy_gate_at_0795 (n : ℕ) :
    (√(n:ℝ))^(3+nativeCriticalEnergyTolerance (159/200)/4)=
      (n:ℝ)^((3/2:ℝ)+1/40960) := by
  rw [native_sqrt_power_to_population]
  norm_num [nativeCriticalEnergyTolerance]

theorem native_0795_annealed_critical_tv_given_polynomial_energy (t : ℝ)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (fun z=>
      t4ClassicalBit ((n:ℝ)^((3/2:ℝ)+1/40960)<nativeActualTerminalEnergy n z))) atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) := by
  apply native_0795_annealed_critical_tv_given_only_energy t
  have h (n : ℕ) (z : OriginalRank n) :
    nativeTunedEnergyBad (159/200) n z=
      t4ClassicalBit ((n:ℝ)^((3/2:ℝ)+1/40960)<nativeActualTerminalEnergy n z) := by
    unfold nativeTunedEnergyBad
    rw [native_critical_energy_gate_at_0795]
  have hb (n : ℕ) : nativeTunedEnergyBad (159/200) n=(fun z=>
      t4ClassicalBit ((n:ℝ)^((3/2:ℝ)+1/40960)<nativeActualTerminalEnergy n z)) := funext (h n)
  simp only [hb]
  exact hU

#print axioms native_0795_annealed_critical_tv_given_polynomial_energy
end
end JSP960.CriticalQuery.FixedSample

