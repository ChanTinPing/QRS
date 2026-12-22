module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter MeasureTheory Set Metric
open scoped Interval Topology
noncomputable section

theorem degree_gate_parameter_deriv_under_integral (F J : ℝ→ℝ→ℝ)
    (a b r C : ℝ) (hb : 0≤b) (hr : 0<r)
    (hF : ∀ x∈ball a r,ContinuousOn (F x) (Icc 0 b))
    (hJ : ContinuousOn (J a) (Icc 0 b))
    (hB : ∀ t∈Ioc 0 b,∀ x∈ball a r,‖J x t‖≤C)
    (hD : ∀ t∈Ioc 0 b,∀ x∈ball a r,HasDerivAt (fun y=>F y t) (J x t) x) :
    HasDerivAt (fun x=>∫ t in (0:ℝ)..b,F x t) (∫ t in (0:ℝ)..b,J a t) a := by
  let μ := volume.restrict (Ioc (0:ℝ) b)
  rw [intervalIntegral.integral_of_le hb]
  simp_rw [intervalIntegral.integral_of_le hb]
  have hball : ∀ᶠ x in 𝓝 a,x∈ball a r := ball_mem_nhds a hr
  have hN : ∀ᶠ x in 𝓝 a,AEStronglyMeasurable (F x) μ :=
    hball.mono (fun x hx=>
      ((hF x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hInt : Integrable (F a) μ :=
    ((hF a (mem_ball_self hr)).intervalIntegrable_of_Icc hb).1
  have hJm : AEStronglyMeasurable (J a) μ :=
    (hJ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hae : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) b := ae_restrict_mem measurableSet_Ioc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound:=fun _=>C) (Metric.ball_mem_nhds _ hr)
    hN hInt hJm (hae.mono hB) (integrable_const _) (hae.mono hD)).2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
