module

public import FVGibbsFields
@[expose] public section

/-!
# Convergence of the flip flows

A logistic rate is Lipschitz in the local spin field. On a good
subsequence, the limiting and finite laws therefore share the
same continuous cylinder approximation in mean. The integrated
detailed-balance equation passes to this limit.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {β σ : ℝ} {ω : Ω} {p : State} {j : Selection}

private def logistic (x : ℝ) := 1 / (1 + exp x)

private theorem log_le (x y : ℝ) : logistic x - logistic y ≤ |x-y| := by
  have h : (x-y+1)*exp y ≤ exp x := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
    rwa [← exp_add, sub_add_cancel] at this
  have h₁ : exp y - exp x ≤ |x-y| * exp y := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) (exp_pos y).le]
  have h₂ : exp y ≤ (1 + exp x)*(1 + exp y) := by
    nlinarith [exp_pos x, exp_pos y, mul_pos (exp_pos x) (exp_pos y)]
  calc
    _ = (exp y - exp x) / ((1 + exp x)*(1 + exp y)) := by
      unfold logistic
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg (x-y))))

private def rate (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) (s : Config) :=
  logistic (2 * spin s i * trunc β σ ω i r s)

private theorem rate_cont (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) :
    Continuous (rate β σ ω i r) := by
  have hc : Continuous (fun s : Config => exp (2 * spin s i * trunc β σ ω i r s)) :=
    ((continuous_const.mul (continuous_spin i)).mul (continuous_trunc β σ ω i r)).rexp
  have hn (s : Config) : 1 + exp (2 * spin s i * trunc β σ ω i r s) ≠ 0 :=
    (add_pos zero_lt_one (exp_pos _)).ne'
  exact continuous_const.div (continuous_const.add hc) hn

private theorem rate_approx {s : Config} {i : ℤ} {r : ℕ} {ε : ℝ}
    (h : s ∉ bad β σ ω i r ε) :
    |c β σ ω i s - rate β σ ω i r s| ≤ 2*ε := by
  let a := 2 * spin s i * localField β σ ω i s
  let b := 2 * spin s i * trunc β σ ω i r s
  have hh : |logistic a - logistic b| ≤ |a-b| :=
    abs_sub_le_iff.mpr ⟨log_le _ _, (log_le b a).trans_eq (abs_sub_comm _ _)⟩
  refine hh.trans ?_
  have hs : |spin s i| = 1 := by unfold spin; split <;> norm_num
  unfold a b
  rw [← mul_sub, abs_mul, abs_mul, hs, mul_one, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (approx_field h) (by norm_num)

private theorem test_error (β σ : ℝ) (ω : Ω) (p : State) {i : ℤ} {r : ℕ} {ε : ℝ}
    (he : 0 < ε) {f : Config → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s, |f s| ≤ M) (hd : (p : Measure Config).real (bad β σ ω i r ε) ≤ ε) :
    |(∫ s, f s * c β σ ω i s ∂(p : Measure Config)) -
     (∫ s, f s * rate β σ ω i r s ∂(p : Measure Config))| ≤ M * (3*ε) := by
  let B := bad β σ ω i r ε
  have hB : MeasurableSet B := measurable_bad _ _ _ _ _ _
  have h₁ : Integrable (fun s => f s * c β σ ω i s) (p : Measure Config) := by
    refine .of_bound (hf.measurable.mul (measurable_c _ _ _ _)).aestronglyMeasurable
      M (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos _ _ _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c_le_one _ _ _ _ _)).trans (hb s)
  have h₂ : Integrable (fun s => f s * rate β σ ω i r s) (p : Measure Config) :=
    (hf.mul (rate_cont _ _ _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hhi := (integrable_const (μ := (p : Measure Config)) (M * (2*ε))).add
    ((integrable_const M).indicator hB)
  rw [← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono ?_ hhi ?_).trans ?_)
  · exact (h₁.sub h₂).abs
  · intro s
    change |f s * c β σ ω i s - f s * rate β σ ω i r s| ≤
      M * (2*ε) + B.indicator (fun _ => M) s
    rw [← mul_sub, abs_mul]
    by_cases hs : s ∈ B
    · have hp : 0 < rate β σ ω i r s := by unfold rate logistic; positivity
      have hu : rate β σ ω i r s ≤ 1 := by
        unfold rate logistic
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_add_of_nonneg_right (exp_pos _).le
      have hh : |c β σ ω i s - rate β σ ω i r s| ≤ 1 := by
        have := c_pos β σ ω i s
        have := c_le_one β σ ω i s
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hs]
      exact ((mul_le_of_le_one_right (abs_nonneg _) hh).trans (hb s)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hs, add_zero]
      exact mul_le_mul (hb s) (rate_approx hs) (abs_nonneg _) hM
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
      integral_const, probReal_univ, one_smul, integral_indicator hB, setIntegral_const,
      smul_eq_mul]
    change (p : Measure Config).real B ≤ ε at hd
    nlinarith [mul_le_mul_of_nonneg_right hd hM]

theorem tendsto_flow {u : ℕ → ℕ}
    (ht : Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p))
    (hg : ∀ (i : ℤ) (ε δ : ℝ), 0 < ε → 0 < δ → ∀ R : ℕ, ∃ r ≥ R,
      ∀ᶠ n in atTop, risk β σ j (u n) ω i r ε ≤ δ)
    (i : ℤ) {f : Config → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ s, f s * c β σ ω i s ∂(plus β σ j (u n) ω : Measure Config))
      atTop (𝓝 (∫ s, f s * c β σ ω i s ∂(p : Measure Config))) := by
  let F := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  let M := ‖F‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hb (s : Config) : |f s| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm s).trans (le_add_of_nonneg_right zero_le_one)
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  let ε := δ / (12 * M)
  have he : 0 < ε := by unfold ε; positivity
  have hε : M * (3*ε) = δ / 4 := by unfold ε; field_simp; ring
  obtain ⟨r,_,hr⟩ := hg i ε ε he he 0
  have hlim := test_error β σ ω p he hf hM.le hb (risk_limit ht β σ ω i r ε he.le hr)
  have ht' : Tendsto (fun n => ∫ s, f s * rate β σ ω i r s
      ∂(plus β σ j (u n) ω : Measure Config)) atTop
      (𝓝 (∫ s, f s * rate β σ ω i r s ∂(p : Measure Config))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (.mkOfCompact ⟨_,hf.mul (rate_cont β σ ω i r)⟩)
  filter_upwards [hr, Metric.tendsto_nhds.mp ht' (δ/4) (by positivity)] with n hn hn'
  have hfin := test_error β σ ω (plus β σ j (u n) ω) he hf hM.le hb hn
  rw [Real.dist_eq] at hn' ⊢
  rw [hε] at hlim hfin
  rw [abs_lt] at hn' ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlim
  obtain ⟨h₃,h₄⟩ := abs_le.mp hfin
  constructor <;> linarith

theorem limit_balance (hj : Middle j) (hg : IsGoodLimit β σ j ω p)
    (hb : ∀ n i, i ∈ block j n → Balance β σ ω (plus β σ j n ω) i) :
    Fields β σ ω p ∧ ∀ i, Balance β σ ω p i := by
  refine ⟨fields_limit hg,?_⟩
  obtain ⟨u,hu,ht,hr⟩ := hg
  intro i f hf
  refine tendsto_nhds_unique (tendsto_flow ht hr i hf)
    ((tendsto_flow ht hr i (hf.comp (continuous_toggle i))).congr' ?_)
  filter_upwards [hu.tendsto_atTop.eventually (eventually_atTop.mpr (exhaust hj i))] with n hn
  exact (hb (u n) i hn f hf).symm

end
end FVGibbs
