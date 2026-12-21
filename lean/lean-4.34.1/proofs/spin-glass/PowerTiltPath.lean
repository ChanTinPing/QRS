module

public import PowerTiltSmooth
public import PowerTiltBarrier
@[expose] public section

/-! # Differentiating the barrier along the correlation path -/

namespace PowerTilt.Smooth
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] (m : Smooth I)

def H (r : ℝ) := ∫ x, f (m.Z r x) ∂std I

def P (r : ℝ) (x : Space I) :=
  df (m.Z r x) * (r * scale r ^ 3 * m.mean r x + scale r * m.T r x)

theorem mean_cont (r : ℝ) (x : Space I) : ContinuousAt (fun t => m.mean t x) r := by
  refine tendsto_integral_filter_of_dominated_convergence (F := fun t y => m.g (param t (x,y)).2)
    (μ := std I) (fun _ => 1) (Eventually.of_forall fun t =>
      (m.mean_int t x).aestronglyMeasurable) (Eventually.of_forall fun t =>
      ae_of_all _ fun y => ?_) (integrable_const _) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (m.range _).1]
    exact (m.range _).2
  · have hc := m.cont
    exact (show Continuous (fun t => m.g (param t (x,y)).2) by unfold param; fun_prop).tendsto _

theorem H_cont {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) : ContinuousAt m.H r := by
  have hs : ContinuousAt scale r := by
    exact ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).inv₀
      (sqrt_pos.mpr (show 0 < 1-r^2 by nlinarith [hr.1,hr.2])).ne'
  refine tendsto_integral_filter_of_dominated_convergence (F := fun t x => f (m.Z t x))
    (μ := std I) (fun _ => 1) (Eventually.of_forall fun t =>
      (continuous_f.measurable.comp (m.Z_meas t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => ?_)
  · have hh := f_range (m.Z_nonneg t x)
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact hh.2
  · exact (continuous_f.tendsto _).comp (hs.mul (m.mean_cont r x))

theorem f_int (r : ℝ) : Integrable (fun x => f (m.Z r x)) (std I) := by
  apply Integrable.of_bound (continuous_f.measurable.comp (m.Z_meas r)).aestronglyMeasurable 1
  refine ae_of_all _ fun x => ?_
  have hh := f_range (m.Z_nonneg r x)
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg hh.1]
  exact hh.2

theorem H_le (r : ℝ) : m.H r ≤ 1 :=
  (integral_mono (m.f_int r) (integrable_const 1)
    (fun x => (f_range (m.Z_nonneg r x)).2)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

theorem mean_meas (r : ℝ) : Measurable (m.mean r) := by
  have hc := m.cont
  have hm : Measurable (fun z : Pair I => m.g (param r z).2) := by unfold param; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem P_meas (r : ℝ) : Measurable (m.P r) :=
  (continuous_df.measurable.comp (m.Z_meas r)).mul
    ((measurable_const.mul (m.mean_meas r)).add (measurable_const.mul (m.T_meas r)))

theorem P_bound {r C : ℝ} (hr : 0 ≤ r) (hb : r ≤ 1) (hc : scale r ≤ C)
    (x : Space I) : ‖m.P r x‖ ≤
      C^3 + C * (∫ y, envelope C (1/3) (x,y) ∂std I) := by
  have hn : 0 ≤ scale r := by unfold scale; positivity
  have hm := m.mean_range r x
  have hs : |r / √(1-r^2)| ≤ C := by
    rw [div_eq_mul_inv]
    change |r * scale r| ≤ C
    rw [abs_of_nonneg (mul_nonneg hr hn)]
    exact (mul_le_of_le_one_left hn hb).trans hc
  rw [Real.norm_eq_abs, P, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (df_bound (m.Z_nonneg r x))).trans
    ((abs_add_le _ _).trans ?_)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr (pow_nonneg hn 3)) hm.1),
    abs_mul, abs_of_nonneg hn]
  exact add_le_add ((mul_le_of_le_one_right (by positivity) hm.2).trans
    ((mul_le_of_le_one_left (by positivity) hb).trans (pow_le_pow_left₀ hn hc _)))
    (mul_le_mul hc (m.T_bound hs x) (abs_nonneg _) (hn.trans hc))

theorem H_deriv {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt m.H (∫ x, m.P r x ∂std I) r := by
  let C := scale r + 1
  have hS : {t | t ∈ Set.Ioo (0:ℝ) 1 ∧ scale t < C} ∈ 𝓝 r :=
    Filter.inter_mem (Ioo_mem_nhds hr.1 hr.2)
      ((scale_deriv hr).continuousAt.eventually (gt_mem_nhds
        (show scale r < C from lt_add_one _)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => f (m.Z t x)) (F' := m.P) (μ := std I)
    (bound := fun x => C^3 + C * (∫ y, envelope C (1/3) (x,y) ∂std I)) hS
    (Eventually.of_forall fun s => (m.f_int s).aestronglyMeasurable)
    (m.f_int r) (m.P_meas r).aestronglyMeasurable
    (ae_of_all _ fun x _ ht => m.P_bound ht.1.1.le ht.1.2.le ht.2.le x)
    ((integrable_const _).add ((env_int C (1/3)).integral_prod_left.const_mul C))
    (ae_of_all _ fun x t ht =>
      (f_diff (m.Z t x)).comp_of_eq t ((scale_deriv ht.1).fun_mul (m.mean_deriv ht.1 x)) rfl)).2

end
end PowerTilt.Smooth
