module

public import TrueFourCycleIndependentOffShortActualReleaseLiveLower
public import TrueFourCycleIndependentOffShortActualOrderedWidthMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

/-- True gradient exponent, including the moving stripe. In
particular sigma must not be silently bounded by κ/10. -/
def offShortReleaseGradientExponent : ℝ := 3*offShortReleaseV+offFreshShortSigma

theorem off_short_release_exact_gradient_rate_margins :
    let ω := offShortReleaseGradientExponent
    let κ := offDeepEta
    let σ := offFreshShortSigma
    ω+offShortReleaseV-2*κ+κ/10≤ -offShortReleaseGamma ∧
    ω+4*offShortReleaseV+σ-κ+κ/10≤ -offShortReleaseGamma ∧
    ω-2*κ+κ/10≤ -offShortReleaseGamma ∧
    ω-1+κ/10≤ -offShortReleaseGamma := by
  norm_num [offShortReleaseGradientExponent,offShortReleaseV,offFreshShortSigma,
    offDeepEta,offDeepM,offDeepGamma,offShortReleaseGamma]

/-- Exact pointwise dimension normalization for the accepted step.
The true floor is m*h/6 and the gradient already includes 1/sqrt h.
No multiplication by the number of original edges remains. -/
theorem off_short_release_step_factor
    (N m h q C W R : ℝ) (ω : ℝ)
    (hN : 0<N) (hm : 0< m) (hh : 0<h) (_hq : 0≤q) (hq' : q≤(Real.sqrt h)⁻¹)
    (hC : 0≤C) (hW : 0≤W) (hR : 0≤R) :
    (2*(C*Real.sqrt N*N^ω/Real.sqrt h)/(m*h/6))*(q*W*R)/N^(3/2:ℝ) ≤
    (3/m)*(4*C*N^ω*(W/(N*h))*(R/h)) := by
  have hHs : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hNs : 0<Real.sqrt N := Real.sqrt_pos.2 hN
  have hCoeff : 0≤(2*(C*Real.sqrt N*N^ω/Real.sqrt h)/(m*h/6))*W*R/N^(3/2:ℝ) := by positivity
  calc
    _ = ((2*(C*Real.sqrt N*N^ω/Real.sqrt h)/(m*h/6))*W*R/N^(3/2:ℝ))*q := by ring
    _ ≤ ((2*(C*Real.sqrt N*N^ω/Real.sqrt h)/(m*h/6))*W*R/N^(3/2:ℝ))*((Real.sqrt h)⁻¹) :=
      mul_le_mul_of_nonneg_left hq' hCoeff
    _ = _ := by
      have hPw : N^(3/2:ℝ)=N*Real.sqrt N := by
        rw [show (3/2:ℝ)=1+(1/2) by ring,Real.rpow_add hN,
          Real.rpow_one,Real.sqrt_eq_rpow]
      rw [hPw]
      field_simp [hN.ne', hNs.ne', hm.ne', hh.ne', hHs.ne']
      linear_combination -(12*C*Real.sqrt N*N^ω*W*R*m*N*h) * (Real.sq_sqrt hh.le)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
