module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

/-! From bounded continuous multiplier tests to support on actual
fixed points. No convergence in total variation or countable
atomwise convergence of the empirical posterior law is required. -/
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Response.ERLower

variable {X 𝕀 G : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem event_residual_zero {μ : ProbabilityMeasure X} {u : G → ProbabilityMeasure X}
    {F : Filter G} [NeBot F] (hμ : Tendsto u F (𝓝 μ))
    (f : X →ᵇ ℝ)
    (h : ∀ g : X →ᵇ ℝ,Tendsto (fun n => ∫ x, f x*g x ∂(u n : Measure X)) F (𝓝 0)) :
    ∀ᵐ x ∂(μ : Measure X), f x=0 := by
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (f*f)
  have E := tendsto_nhds_unique H (h f)
  have hI : Integrable (fun x => f x*f x) (μ : Measure X) := by
    exact (f*f).integrable _
  have hE : ∀ᵐ x ∂(μ : Measure X), f x*f x=0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) hI).mp E
  filter_upwards [hE] with x hx
  exact mul_self_eq_zero.mp hx

theorem support_fixed_of_multipliers [Countable 𝕀]
    {μ : ProbabilityMeasure X} {u : G → ProbabilityMeasure X} {F : Filter G} [NeBot F]
    (hμ : Tendsto u F (𝓝 μ))
    (update : X → X) (residual : 𝕀 → X →ᵇ ℝ)
    (hsep : ∀ x,(∀ a,residual a x=0) → update x=x)
    (h : ∀ a (g : X →ᵇ ℝ),
      Tendsto (fun n => ∫ x,residual a x*g x ∂(u n : Measure X)) F (𝓝 0)) :
    ∀ᵐ x ∂(μ : Measure X),update x=x := by
  have hh := ae_all_iff.mpr (fun a => event_residual_zero hμ (residual a) (h a))
  exact hh.mono hsep

end Response.ERLower

#print axioms Response.ERLower.support_fixed_of_multipliers
