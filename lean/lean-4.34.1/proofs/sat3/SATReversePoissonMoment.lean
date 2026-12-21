module

public import SATEnergyCountedPoisson
public import SATEnergyPhysicalArmPrior
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/-! Keep the actual Poisson count; integrability of a nonnegative
one-clause product multiplier implies exponential integrability of
the full multiplicative arm, in the exact same physical law. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory ProbabilityTheory Response.ER Real
open Response.SATModel.EnergyBridge

namespace Response.SATModel.ReverseReport

def armProd {A : Type} (g : A → ℝ) (x : CountedReport A) : ℝ :=
  ∏ j,g (x.2 j)

theorem armProd_measurable {A : Type} [MeasurableSpace A] {g : A → ℝ} (hg : Measurable g) :
    Measurable (armProd g) := by
  apply measurable_of_sigma_components
  intro k
  change Measurable (fun x : Fin k → A => ∏ i,g (x i))
  exact Finset.measurable_prod _ (fun (i : Fin k) _ => hg.comp (measurable_pi_apply i))

theorem armProd_nonneg {A : Type} {g : A → ℝ} (h : ∀ x,0≤g x) (x : CountedReport A) :
    0 ≤ armProd g x := Finset.prod_nonneg (fun i _ => h (x.2 i))

theorem counted_prod_integrable {A : Type} [MeasurableSpace A] (ν : ProbabilityMeasure A)
    {g : A → ℝ} (hg : Measurable g) (hi : Integrable g ν.toMeasure) (h0 : ∀ x,0 ≤ g x)
    {d : ℝ} (hd : 0 ≤ d) :
    Integrable (armProd g) (countedPoisson d ν).toMeasure := by
  let t := ∫ a, g a ∂ν.toMeasure
  let μ (k : ℕ) := (arityLayer ν k).toMeasure
  let p (k : ℕ) := ENNReal.ofReal (poissonMass d k)
  have ht : 0≤t := integral_nonneg h0
  have hpi (k : ℕ) : Integrable (fun x : Fin k → A => ∏ i, g (x i)) (piReport ν.toMeasure k) :=
    Integrable.fintype_prod (fun _ => hi)
  have hS (k : ℕ) : Integrable (armProd g) (μ k) := by
    change Integrable (armProd g) (Measure.map (Sigma.mk k) (piReport ν.toMeasure k))
    exact (integrable_map_measure (armProd_measurable hg).aestronglyMeasurable
      (measurable_sigma_mk_of k).aemeasurable).mpr (hpi k)
  have hI (k : ℕ) : ∫ x,‖armProd g x‖ ∂(p k • μ k) = poissonMass d k*t^k := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (armProd_nonneg h0 _)]
    rw [integral_smul_measure,show (p k).toReal=poissonMass d k from ENNReal.toReal_ofReal (mass_nonneg hd k)]
    change poissonMass d k * (∫ x,(armProd g x) ∂Measure.map (Sigma.mk k) (piReport ν.toMeasure k)) = _
    rw [integral_map (measurable_sigma_mk_of k).aemeasurable (armProd_measurable hg).aestronglyMeasurable]
    congr 1
    change (∫ x : Fin k → A,∏ i,g (x i) ∂Measure.pi (fun _ => ν.toMeasure)) = t^k
    rw [integral_fintype_prod_eq_pow,Fintype.card_fin]
  change Integrable (armProd g) (Measure.sum fun k =>
      ENNReal.ofReal (poissonMass (max d 0) k) • μ k)
  rw [max_eq_left hd]
  change Integrable (armProd g) (Measure.sum fun k => p k • μ k)
  refine integrable_sum_measure (μ := fun k => p k • μ k)
    (fun k => (hS k).smul_measure ENNReal.ofReal_ne_top) ?_
  change Summable (fun k => ∫ x,‖armProd g x‖ ∂(p k • μ k))
  simp_rw [hI]
  have hM := (mass_total (d := d*t) (mul_nonneg hd ht)).mul_left (exp (d*t-d))
  apply hM.summable.congr
  intro k
  unfold poissonMass
  rw [← mul_div_assoc,← mul_assoc,← exp_add,show d*t-d+ -(d*t) = -d by ring,mul_pow]
  ring

#print axioms counted_prod_integrable
end Response.SATModel.ReverseReport
