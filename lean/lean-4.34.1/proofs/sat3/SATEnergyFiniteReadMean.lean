module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-!
# The actual finite-label average and its integrability

This is the literal fibre formula for a conditional scalar average.
The convergence proof uses Mathlib's existing Lévy theorem rather
than duplicating a martingale limit.
-/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Function
namespace Response.SATModel.EnergyBridge

variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]

def finiteReadMean (μ : Measure Ω) (read : Ω → A) (f : Ω → ℝ) (a : A) : ℝ :=
  (∫ x in read ⁻¹' {a}, f x ∂μ)/μ.real (read ⁻¹' {a})

variable (μ : Measure Ω) [IsFiniteMeasure μ] {read : Ω → A} (hr : Measurable read)

include hr

theorem readFinite_integrable (g : A → ℝ) : Integrable (fun x => g (read x)) μ := by
  let C : ℝ := ∑ a,|g a|
  have hG : Measurable g := measurable_of_countable g
  refine (integrable_const C).mono' (hG.comp hr).aestronglyMeasurable ?_
  exact .of_forall (fun x => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun a _ => abs_nonneg (g a)) (Finset.mem_univ (read x)))

end Response.SATModel.EnergyBridge
