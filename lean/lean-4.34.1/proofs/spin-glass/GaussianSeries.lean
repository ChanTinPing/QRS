module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
@[expose] public section

/-!
# A countable Gaussian series in mean square

The limit is a measurable representative of an L² element. Convergence
uses all finite subsets ordered by inclusion, so no ordering of the two
boundary tails is part of the definition.
-/

namespace GaussianSeries
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal ENNReal Topology

abbrev Idx := ℕ × Bool
abbrev Row := Idx → ℝ

def source : Measure Row := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure source := by unfold source; infer_instance

def trunc (c : Idx → ℝ) (s : Finset Idx) (x : Row) : ℝ := ∑ i ∈ s, c i * x i

theorem measurable_trunc (c : Idx → ℝ) (s : Finset Idx) : Measurable (trunc c s) := by
  unfold trunc
  fun_prop

/-- The Gaussian law of a finite truncation with the sum of the coordinate variances. -/
theorem trunc_law (c : Idx → ℝ) (s : Finset Idx) :
    source.map (trunc c s) = gaussianReal 0 (∑ i ∈ s, c i ^ 2).toNNReal := by
  let X : Idx → Row → ℝ := fun i x => c i * x i
  have hx : iIndepFun X source :=
    iIndepFun_infinitePi (P := fun _ : Idx => gaussianReal 0 1)
      (X := fun i x => c i * x) (by fun_prop)
  have he (i : Idx) :
      source.map (X i) = gaussianReal 0 (c i ^ 2).toNNReal := by
    change source.map ((fun x : ℝ => c i * x) ∘ fun x : Row => x i) = _
    rw [← Measure.map_map (show Measurable (fun x : ℝ => c i * x) by fun_prop)
      (show Measurable (fun x : Row => x i) from measurable_pi_apply i)]
    unfold source
    rw [Measure.infinitePi_map_eval, gaussianReal_map_const_mul]
    simp [Real.toNNReal_of_nonneg (sq_nonneg (c i))]
  apply Measure.ext_of_charFun
  change charFun (source.map (fun x => ∑ i ∈ s, X i x)) = _
  rw [iIndepFun.charFun_map_fun_finsetSum_eq_prod (X := X) (fun i _ =>
    (measurable_const.mul (measurable_pi_apply i)).aemeasurable) (hx.restrict s)]
  ext t : 1
  simp only [Finset.prod_apply, he, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]

/-- A finite Gaussian sum as an element of the common mean-square space. -/
def approx (c : Idx → ℝ) (s : Finset Idx) : Lp ℝ 2 source :=
  (show MemLp (trunc c s) 2 source from
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (show MeasurePreserving (trunc c s) source
        (gaussianReal 0 (∑ i ∈ s, c i ^ 2).toNNReal) from
          ⟨measurable_trunc c s, trunc_law c s⟩)).toLp _

private theorem approx_ae (c : Idx → ℝ) (s : Finset Idx) :
    ⇑(approx c s) =ᵐ[source] trunc c s :=
  MemLp.coeFn_toLp _

private theorem dist_sq (c : Idx → ℝ) {s t : Finset Idx} (h : s ⊆ t) :
    dist (approx c t) (approx c s) ^ 2 = (∑ i ∈ t, c i ^ 2) - ∑ i ∈ s, c i ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← Finset.sum_sdiff_eq_sub h]
  have hsq : 0 ≤ ∑ i ∈ t \ s, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgv := variance_id_gaussianReal (μ := 0) (v := (∑ i ∈ t \ s, c i ^ 2).toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable, Real.coe_toNNReal _ hsq] at hgv
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hgv
  rw [← hgv, ← trunc_law c (t \ s), integral_map (measurable_trunc c _).aemeasurable
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (approx c t) (approx c s), approx_ae c t, approx_ae c s]
    with x hex ht hs
  simp only [hex, Pi.sub_apply, ht, hs, Real.inner_apply, trunc, Finset.sum_sdiff_eq_sub h,
    sq]


private theorem cauchy {c : Idx → ℝ} (hc : Summable (fun i => c i ^ 2)) :
    CauchySeq (approx c) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨s, hs⟩ := Metric.cauchySeq_iff'.mp hc.hasSum.cauchySeq (ε^2) (sq_pos_of_pos he)
  refine ⟨s, fun t ht => ?_⟩
  have ht' : dist (approx c t) (approx c s) ^ 2 < ε ^ 2 := by
    rw [dist_sq c ht]
    exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq] using hs t ht)
  exact (sq_lt_sq₀ dist_nonneg he.le).mp ht'

/-- Mean-square limit of the finite truncations. -/
def limitLp (c : Idx → ℝ) : Lp ℝ 2 source := limUnder atTop (approx c)

private theorem tendsto_approx {c : Idx → ℝ} (hc : Summable (fun i => c i ^ 2)) :
    Tendsto (approx c) atTop (𝓝 (limitLp c)) := by
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy hc))

def value (c : Idx → ℝ) : Row → ℝ := ⇑(limitLp c)

theorem measurable_value (c : Idx → ℝ) : Measurable (value c) :=
  (Lp.stronglyMeasurable (limitLp c)).measurable

theorem l2_limit {c : Idx → ℝ} (hc : Summable (fun i => c i ^ 2)) :
    Tendsto (fun s => eLpNorm (trunc c s - value c) 2 source) atTop (𝓝 0) := by
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (tendsto_approx hc)).congr
  exact fun s => eLpNorm_congr_ae
    ((approx_ae c s).sub (EventuallyEq.rfl (f := value c)))

theorem value_law {c : Idx → ℝ} (hc : Summable (fun i => c i ^ 2)) :
    source.map (value c) = gaussianReal 0 (∑' i, c i ^ 2).toNNReal := by
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset Idx))
  have hd := (tendstoInMeasure_of_tendsto_Lp ((tendsto_approx hc).comp hs)).tendstoInDistribution
    (fun n => (Lp.stronglyMeasurable _).aemeasurable)
  apply Measure.ext_of_charFun
  ext t : 1
  apply tendsto_nhds_unique (hd.tendsto_charFun t)
  have hf (n : ℕ) : source.map (⇑(approx c (s n))) =
      gaussianReal 0 (∑ i ∈ s n, c i ^ 2).toNNReal :=
    (Measure.map_congr (approx_ae c _)).trans (trunc_law c _)
  simp only [Function.comp_apply, hf, charFun_gaussianReal]
  have hvar : Continuous (fun v : ℝ => (↑(v.toNNReal : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hcont : Continuous (fun v : ℝ => Complex.exp ((t : ℂ) * (↑(0 : ℝ)) * Complex.I -
      ↑(v.toNNReal : ℝ) * (t : ℂ) ^ 2 / 2)) :=
    Complex.continuous_exp.comp (continuous_const.sub ((hvar.mul continuous_const).div_const 2))
  exact (hcont.tendsto _).comp (hc.hasSum.comp hs)

end
end GaussianSeries
