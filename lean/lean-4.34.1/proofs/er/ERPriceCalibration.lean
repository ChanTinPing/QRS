module

public import ERReportLimit
public import ERReportMacro
@[expose] public section

/-! A weak limit of laws of calibrated channels remains supported
on calibrated channels. This preserves the first moment separately
from the fixed-report residual. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

open MeasureTheory
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

def bias (p : Probe.Law A) (a : A) (Γ : Channel A) :=
  |(∫ x, x.val a ∂Γ.val) - p.w a|

theorem bias_continuous (p : Probe.Law A) (a : A) : Continuous (bias p a) := by
  let f : Posterior A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => x.val a,(continuous_apply a).comp continuous_subtypeVal⟩
  apply Continuous.abs
  apply Continuous.sub _ continuous_const
  apply continuous_iff_continuousAt.mpr
  intro Γ
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (continuousAt_id (x:=Γ)) f

theorem limit_calibration (p : Probe.Law A)
    {X : Type} {F : Filter X} [NeBot F] {u : X → ProbabilityMeasure (Channel A)}
    {μ : ProbabilityMeasure (Channel A)} (lim : Tendsto u F (𝓝 μ))
    (ok : ∀ i a, (∫ Γ, bias p a Γ ∂(u i).val) = 0) :
    ∀ᵐ Γ ∂μ.val, Calibrated Γ p := by
  apply ae_all_iff.mpr
  intro a
  let f : Channel A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨bias p a,bias_continuous p a⟩
  have he : (∫ Γ, f Γ ∂μ.val) = 0 := by
    refine tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f) ?_
    exact tendsto_const_nhds.congr (fun i => (ok i a).symm)
  have : IsProbabilityMeasure μ.val := μ.property
  have h := (integral_eq_zero_iff_of_nonneg (f:=fun Γ => f Γ)
    (fun _ => abs_nonneg _) (f.integrable _)).mp he
  filter_upwards [h] with Γ hΓ
  exact sub_eq_zero.mp (abs_eq_zero.mp hΓ)

#print axioms limit_calibration
end Response.ERLower.ReportFixed
