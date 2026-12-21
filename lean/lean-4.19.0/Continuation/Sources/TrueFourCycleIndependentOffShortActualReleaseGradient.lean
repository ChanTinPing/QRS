module

public import TrueFourCycleIndependentOffShortActualReleaseRelativeMoment
public import TrueFourCycleFreshShortDeepGradientParameters
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

/-- During the real accepted process the center is the adapted
deterministic nominal density. Forecast recentering is not done
inside the stopped sum. -/
def offShortReleaseActualGradient (N : ℕ) (base : Offer) (G : Graph) (e : Edge) : ℝ :=
  if hl : e.1<N then if hr : e.2<N then
    signedGradient (signedCenter (nativePrefixGradientField N G base)
      (nativeDegreeScale N/(N:ℝ))) ⟨e.1,hl⟩ ⟨e.2,hr⟩
  else 0 else 0

def offShortReleaseGradientBound (N i : ℕ) : ℝ :=
  (12^4*28040*bflSignedWeight offDeepM 1 0)*Real.sqrt (N:ℝ)*
    (N:ℝ)^(3*offShortReleaseV+offFreshShortSigma)/Real.sqrt (sharedBFLD N i)

theorem off_short_release_actual_gradient_bound :
    ∀ᶠ N : ℕ in atTop, ∀ i G,offDeepWheelGood N i G→∀ base e,
      |offShortReleaseActualGradient N base G e|≤offShortReleaseGradientBound N i := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_fresh_short_native_nominal_gradient_fixed hv hv5] with N hN
  intro i G hg base e
  have hC : 0≤offShortReleaseGradientBound N i := by
    unfold offShortReleaseGradientBound bflSignedWeight
    positivity
  unfold offShortReleaseActualGradient
  split
  · rename_i hl
    split
    · rename_i hr
      exact hN i G hg base ⟨e.1,hl⟩ ⟨e.2,hr⟩
    · simpa only [abs_zero] using hC
  · simpa only [abs_zero] using hC

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
