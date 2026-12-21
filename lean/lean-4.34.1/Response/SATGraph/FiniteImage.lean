module

public import Response.SATGraph.Occupancy
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

/-! Exact finite readings inside the weak probability space. -/
open scoped Classical Topology BoundedContinuousFunction
open Finset Response.ER Response.ER.Probe MeasureTheory
noncomputable section
namespace Response.SATGraph

namespace FiniteImage

variable {I X Y : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [Fintype I] [DecidableEq I]

def law (p : Probe.Law X) : ProbabilityMeasure X :=
  ⟨∑ x, (ENNReal.ofReal (p.w x)) • Measure.dirac x,by
    refine ⟨?_⟩
    simp only [_root_.sum_apply, _root_.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x),p.total,ENNReal.ofReal_one]⟩

theorem one (p : Probe.Law X) (x : X) : (law p : Measure X).real {x} = p.w x := by
  rw [measureReal_def]
  simp [law,_root_.smul_apply,Pi.single_apply,
    ENNReal.toReal_ofReal (p.nonneg x)]

theorem single (p : Probe.Law X) (u : X → Y) (f : Y → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂((law p).map u : Measure Y)) = avg p (fun x => f (u x)) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_finite u).aemeasurable hf.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [one,smul_eq_mul,avg]

theorem tuple (p : Probe.Law X) (u : I → X → Y) (f : (I → Y) → ℝ) (hf : Measurable f) :
    (∫ ys, f ys ∂(ProbabilityMeasure.pi (fun i => (law p).map (u i)) : Measure (I → Y))) =
      avg (iid p I) (fun xs => f (fun i => u i (xs i))) := by
  simp only [ProbabilityMeasure.toMeasure_pi,ProbabilityMeasure.toMeasure_map]
  rw [← Measure.pi_map_pi (fun i => (measurable_of_finite (u i)).aemeasurable)]
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [avg,iid,smul_eq_mul]
  refine sum_congr rfl fun xs _ => ?_
  rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  exact congrArg (· * f (fun i => u i (xs i)))
    (prod_congr rfl fun i _ => one p _)

end FiniteImage
end Response.SATGraph
