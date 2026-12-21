module

public import TrueFourCycleIndependentOffShortActualReciprocalBudgetSmall
public import TrueFourCycleIndependentOffNativeRetainedNumeric
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

def offShortReleaseV : ℝ := offDeepEta/10000
def offShortReleaseC : ℝ := offDeepEta/10
def offShortReleaseGamma : ℝ := offDeepEta/2

/-- Uniform numerical margins at the very same thin cut. These are
chosen with slack to absorb the fixed-arm polynomial factors. -/
theorem off_short_release_exponents :
    0<offShortReleaseV ∧ 0<offShortReleaseGamma ∧
      offShortReleaseC+offShortReleaseV-2*offDeepEta≤ -offShortReleaseGamma ∧
      offShortReleaseC+4*offShortReleaseV+(1/(offDeepM:ℝ)-offDeepGamma)-offDeepEta≤
        -offShortReleaseGamma ∧
      offShortReleaseC-1≤ -offShortReleaseGamma := by
  norm_num [offShortReleaseV,offShortReleaseC,offShortReleaseGamma,
    offDeepEta,offDeepM,offDeepGamma]

/-- Substitute the fixed thin-cut exponents in the actual stopped
budget, after gradient and live-face normalization. This is the
uniform one-step envelope entering the accepted harmonic sum. -/
theorem off_short_release_power_envelope (N C : ℝ) (hN : 1≤N) (hC : 0≤C) :
    C*(N^(offShortReleaseC+offShortReleaseV-2*offDeepEta)+
      N^(offShortReleaseC+4*offShortReleaseV+(1/(offDeepM:ℝ)-offDeepGamma)-offDeepEta)+
      N^(offShortReleaseC-1)) ≤ (3*C)*N^(-offShortReleaseGamma) := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := off_short_release_exponents
  have hsum := add_le_add
    (add_le_add (Real.rpow_le_rpow_of_exponent_le hN h₁)
      (Real.rpow_le_rpow_of_exponent_le hN h₂))
    (Real.rpow_le_rpow_of_exponent_le hN h₃)
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)

end
end JSP960.TrueFourCycle
