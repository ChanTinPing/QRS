module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Response.SATSign
open MeasureTheory Finset

/-- Compound Poisson multiplication. The formula applies to the
integrals for iid arms with no approximations and no finite-list
assumptions about the number of actual warnings. -/
theorem poisson_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (F : Ω → ℝ) (rate : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-rate) * rate^n / (n.factorial : ℝ)) *
      ∫ x : Fin n → Ω, (∏ i, F (x i)) ∂Measure.pi (fun _ => μ))
      (Real.exp (rate*((∫ x,F x ∂μ)-1))) := by
  let a := ∫ x,F x ∂μ
  have hi (n : ℕ) :
      (∫ x : Fin n → Ω, (∏ i, F (x i)) ∂Measure.pi (fun _ => μ)) = a^n := by
    rw [integral_fin_nat_prod_eq_prod (fun _ => F)]
    simp [a]
  simp_rw [hi]
  have ht := (NormedSpace.expSeries_div_hasSum_exp (rate*a)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -rate+rate*a = rate*(a-1) by ring] at ht
  convert ht using 1
  funext n
  rw [mul_pow]
  ring

/-- The polynomial sampled by the Schur certificate. Compactness supplies
the finite integrability for all signed binomial terms. -/
theorem paired_stay_moment {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Continuous f) (j : ℕ) :
    (∫ p : Ω × Ω, (1-f p.1*f p.2)^j ∂μ.prod μ) =
      ∑ k ∈ range (j+1), (-1)^k * (j.choose k : ℝ) * (∫ x, (f x)^k ∂μ)^2 := by
  have he (p : Ω × Ω) :
      (1-f p.1*f p.2)^j = ∑ k ∈ range (j+1), ((-1)^k * (j.choose k : ℝ)) *
        ((f p.1)^k * (f p.2)^k) := by
    rw [show 1-f p.1*f p.2 = -(f p.1*f p.2)+1 by ring, add_pow]
    apply sum_congr rfl
    intro k _
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_prod_mul (fun x => (f x)^k) (fun x => (f x)^k), pow_two]
  · intro k _
    have hc : Continuous (fun p : Ω × Ω =>
        ((-1:ℝ)^k * (j.choose k : ℝ)) * ((f p.1)^k * (f p.2)^k)) :=
      continuous_const.mul (((hf.comp continuous_fst).pow k).mul ((hf.comp continuous_snd).pow k))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Response.SATSign
