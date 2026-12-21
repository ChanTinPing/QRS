module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section

/-! True finite posterior responses are tested against continuous
bounded functions while their acceptance mass is retained. Then a
zero-validity fibre has no discontinuity. -/
open Real Finset Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Response.ERLower

variable {X A I : Type} [TopologicalSpace X] [Fintype A]

def massTest (y : X → A → ℝ) (f : (A → ℝ) →ᵇ ℝ) (x : X) :=
  (∑ a,y x a) * f (fun a => y x a / (∑ b,y x b))

theorem continuous_massTest (y : X → A → ℝ) (hy : Continuous y) (f : (A → ℝ) →ᵇ ℝ) :
    Continuous (massTest y f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let Z (x : X) := ∑ a,y x a
  have hZ : Continuous Z := continuous_finsetSum _ (fun a _ => (continuous_apply a).comp hy)
  by_cases hx : Z x=0
  · have hr : massTest y f x=0 := by change Z x*_ = 0; rw [hx,zero_mul]
    change Tendsto (massTest y f) (𝓝 x) (𝓝 (massTest y f x))
    rw [hr]
    have hB : Tendsto (fun z => |Z z| * ‖f‖) (𝓝 x) (𝓝 0) := by
      have h : Tendsto Z (𝓝 x) (𝓝 (Z x)) := hZ.continuousAt
      rw [hx] at h
      simpa only [abs_zero,zero_mul] using h.abs.mul (tendsto_const_nhds (x:=‖f‖))
    have hP (z : X) : |massTest y f z|≤|Z z| * ‖f‖ := by
      change |Z z*f (fun a => y z a/Z z)| ≤ _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _
    have hn := hB.neg
    rw [neg_zero] at hn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn hB (fun z => (abs_le.mp (hP z)).1)
      (fun z => (abs_le.mp (hP z)).2)
  · have hc : ContinuousAt (fun z a => y z a/(Z z)) x := by
      apply continuousAt_pi.mpr
      intro a
      exact ((continuous_apply a).comp hy).continuousAt.div hZ.continuousAt hx
    exact hZ.continuousAt.mul (f.continuous.continuousAt.comp hc)

variable [Fintype I] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] [CompactSpace X]

/-- Integrating a weighted finite response over independent reports
depends continuously on their input law in the weak topology. -/
theorem independent_massTest_continuous (y : (I → X) → A → ℝ) (hy : Continuous y)
    (f : (A → ℝ) →ᵇ ℝ) :
    Continuous (fun ν : ProbabilityMeasure X => ∫ x, massTest y f x ∂(ProbabilityMeasure.pi (fun _ : I => ν))) := by
  let g : (I → X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨massTest y f,continuous_massTest y hy f⟩
  have hDiag : Continuous (fun ν : ProbabilityMeasure X => fun _ : I => ν) :=
    continuous_pi (fun _ => continuous_id)
  have hp : Continuous (fun ν : ProbabilityMeasure X => ProbabilityMeasure.pi (fun _ : I => ν)) :=
    ProbabilityMeasure.continuous_pi.comp hDiag
  apply continuous_iff_continuousAt.mpr
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp.continuousAt) g

end Response.ERLower

#print axioms Response.ERLower.continuous_massTest
#print axioms Response.ERLower.independent_massTest_continuous
