module

public import Response.SAT.Op
public import Response.ER.Transform
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval poissonMass mass_nonneg mass_total)

def poissonMix {X : Type} [MeasurableSpace X] (d : ℝ)
    (p : ℕ → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨Measure.sum (fun j => ENNReal.ofReal (poissonMass (max d 0) j) • (p j).toMeasure),by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [_root_.smul_apply,measure_univ,smul_eq_mul,mul_one]
    have hd : 0 ≤ max d 0 := le_max_right _ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg hd) (mass_total hd).summable,
      (mass_total hd).tsum_eq,ENNReal.ofReal_one]⟩

theorem poisson_sum {X : Type} [MeasurableSpace X] (d : ℝ)
    (p : ℕ → ProbabilityMeasure X) {f : X → ℝ}
    (hf : Integrable f (poissonMix d p).toMeasure) :
    HasSum (fun j => poissonMass (max d 0) j * ∫ x, f x ∂(p j).toMeasure)
      (∫ x, f x ∂(poissonMix d p).toMeasure) := by
  change Integrable f (Measure.sum _) at hf
  apply (hasSum_integral_measure hf).congr_fun
  intro j
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mass_nonneg (le_max_right _ _) _)]
  rfl

theorem poisson_calibrated {ρ : ℕ → Law} {μ : ℕ → ChannelLaw}
    (h : ∀ j, Calibrated (ρ j) (μ j)) (d : ℝ) :
    Calibrated (poissonMix d ρ) (poissonMix d μ) := by
  intro g hg
  have h1 : Continuous (fun p : Input => g p.1) := by fun_prop
  have h2 : Continuous (fun p : Input => p.2.val*g p.1) := by fun_prop
  have h3 : Continuous (fun x : UnitInterval => x.val*g x) := by fun_prop
  constructor
  · apply (poisson_sum d μ (compact_int h1)).unique
    exact (poisson_sum d ρ (compact_int hg)).congr_fun (fun j => by rw [(h j _ hg).1])
  apply (poisson_sum d μ (compact_int h2)).unique
  exact (poisson_sum d ρ (compact_int h3)).congr_fun (fun j => by rw [(h j _ hg).2])
end Response.SAT
