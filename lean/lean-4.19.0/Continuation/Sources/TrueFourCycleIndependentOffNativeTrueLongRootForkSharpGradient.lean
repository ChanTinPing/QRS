module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPriceScale
public import TrueFourCyclePrefixSignedGradientPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.TerminalInvariants
open JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact physical-edge readout of the strict signed gradient. In
particular, no forecast-center speed is invoked during the telescope. -/
theorem off_long_root_sharp_actual_gradient :
    ∃ C>0, ∀ᶠ N : ℕ in atTop,∀ r i G,
      degreeGateStrongPrefix N r nativeGradientA i G → ∀ base e,
        |offShortReleaseActualGradient N base G e|≤
          C*Real.sqrt (N:ℝ)*(N:ℝ)^(-(terminalUniformDegreeExponent/2)) := by
  obtain ⟨C,hC,hG⟩ := native_gradient_guard_power
  refine ⟨C,hC,?_⟩
  filter_upwards [hG] with N hN
  intro r i G hg base e
  let p := nativeDegreeScale N/(N:ℝ)
  have hp : 0≤p := by unfold p nativeDegreeScale; positivity
  have hr : 0≤nativePrefixCenterRadius N := by unfold nativePrefixCenterRadius; positivity
  have hCenter : |p-nativeDegreeScale N/(N:ℝ)|≤4*nativePrefixCenterRadius N*p := by
    have hnon : 0≤4*nativePrefixCenterRadius N*p := by positivity
    simpa [p] using hnon
  unfold offShortReleaseActualGradient
  split
  · rename_i h₁
    split
    · rename_i h₂
      simpa only [nativePrefixCenterRadius] using hN r i G hg p hCenter base ⟨e.1,h₁⟩ ⟨e.2,h₂⟩
    · simp only [abs_zero]
      positivity
  · simp only [abs_zero]
    positivity

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
