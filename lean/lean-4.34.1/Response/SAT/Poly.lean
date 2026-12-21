module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

open MeasureTheory Polynomial Real Filter Finset
open scoped Topology
noncomputable section
namespace Response.SAT.Disk

abbrev Hit := Set.Icc (0:ℝ) 1
abbrev Hits := ProbabilityMeasure Hit

def moment (μ : Hits) (n : ℕ) := ∫ x, x.val^n ∂μ.toMeasure
def Close (μ ν : Hits) (δ : ℝ) :=
  0 ≤ δ ∧ ∀ s : Finset ℕ, ∑ n ∈ s, (moment μ n - moment ν n)^2 ≤ δ^2

def avg (μ : Hits) (f : ℂ → ℂ) := ∫ x, f x.val ∂μ.toMeasure

theorem avg_poly (μ : Hits) (P : ℂ[X]) :
    avg μ P.eval = ∑ i ∈ P.support, P.coeff i * (moment μ i : ℂ) := by
  have hh (i : ℕ) : Continuous (fun x : Hit => P.coeff i * (x.val : ℂ)^i) := by fun_prop
  unfold avg moment
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  rw [integral_finsetSum _ (fun i _ => (hh i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul,← Complex.ofReal_pow,integral_complex_ofReal]

variable {μ ν : Hits} {δ M : ℝ}

theorem Close.poly (h : Close μ ν δ) (P : ℂ[X]) (hm : 0 ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ M) :
    ‖avg μ P.eval - avg ν P.eval‖ ≤ M*δ := by
  have hs : ∑ i ∈ P.support, ‖P.coeff i‖^2 ≤ M^2 := by
    rw [P.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable (by norm_num) (by fun_prop))
    intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z (by simpa using hz)) _
  rw [avg_poly,avg_poly,← Finset.sum_sub_distrib]
  simp only [← mul_sub,← Complex.ofReal_sub]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real]
  have hδ := h.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [Real.norm_eq_abs,sq_abs]
  exact mul_le_mul hs (h.2 _) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)


variable {f : ℂ → ℂ} {R : ℝ}

def power (f : ℂ → ℂ) (i : ℕ) : ℂ := (i.factorial : ℂ)⁻¹ * iteratedDeriv i f 0

theorem series (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun i => power f i * z^i) (f z) := by
  apply (Complex.hasSum_taylorSeries_on_ball hf (show z ∈ Metric.ball 0 R by simpa using hz)).congr_fun
  intro i
  simp only [power,sub_zero,smul_eq_mul]
  ring

theorem approximate (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hR : 1 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z - P.eval z‖ < ε := by
  have h : Summable (fun i => ‖power f i‖) := by
    simpa using (series hf (z := 1) (by simpa using hR)).summable.norm
  have ht := tendstoUniformlyOn_tsum_nat (f := fun i z => power f i * z^i)
    (s := {z : ℂ | ‖z‖ ≤ 1}) h (by
      intro i z hz
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε hε).exists
  refine ⟨∑ i ∈ range n, monomial i (power f i),?_⟩
  intro z hz
  have hx := hn z hz
  rw [(series hf (hz.trans_lt hR)).tsum_eq,dist_eq_norm] at hx
  simpa only [eval_finsetSum,eval_monomial] using hx
end Response.SAT.Disk

