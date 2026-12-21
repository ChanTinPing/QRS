module

public import SignedLaw
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section

/-!
# Correlation derivative

With independent fixed standard inputs `(X,G)`, set `Y = r X + sqrt(1-r²) G`.
Its derivative is `(X-rY)/(1-r²)`. This lets us apply conditional Stein
integration by parts directly to the left field of the joint law.
-/

namespace SignedProof

open GaussianPairLaw MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

open scoped Topology

abbrev standard (I : Type) [Fintype I] : Measure (Pair I) :=
  (centered 1).prod (centered 1)

def speed (r : ℝ) (z : Pair I) (i : I) :=
  z.1 i - r / √(1 - r ^ 2) * z.2 i

theorem noise_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]

omit [Fintype I] in
theorem param_diff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (z : Pair I) (i : I) :
    HasDerivAt (fun b => (param b z).2 i) (speed r z i) r := by
  have h := (((hasDerivAt_pow 2 r).const_sub (1:ℝ)).sqrt (noise_pos hr).ne').mul_const (z.2 i)
  refine ((hasDerivAt_mul_const (x := r) (z.1 i)).add h).congr_deriv ?_
  unfold speed
  norm_num
  ring

omit [Fintype I] in
theorem speed_resid {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (z : Pair I) (i : I) :
    speed r z i = Model.resid r i (param r z) / (1 - r ^ 2) := by
  have h := noise_pos hr
  have he := Real.sq_sqrt h.le
  have hs := Real.sqrt_pos.mpr h
  simp only [speed, Model.resid, param, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring_nf
  nlinarith only [congrArg (fun x => r * z.2 i * x) he]

theorem coord_int (i : I) : Integrable (fun x : Space I => x i) (centered 1) :=
  (measurePreserving_eval (fun _ : I => ProbabilityTheory.gaussianReal 0 1) i).integrable_comp_of_integrable
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by simp))

def envelope (C v : ℝ) (z : Pair I) := ∑ i, (|z.1 i| + C * |z.2 i|) * (v * 3)

theorem env_int (C v : ℝ) : Integrable (envelope C v) (standard I) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : Integrable (fun z : Pair I => z.1 i) (standard I) :=
    measurePreserving_fst.integrable_comp_of_integrable (coord_int i)
  have h2 : Integrable (fun z : Pair I => z.2 i) (standard I) :=
    measurePreserving_snd.integrable_comp_of_integrable (coord_int i)
  exact (h1.abs.add (h2.abs.const_mul C)).mul_const (v * 3)

namespace Model

variable (m : Model U I)

def path (a r : ℝ) (z : Pair I) :=
  Covariance.free (m.w (param r z).1) (m.w (param r z).2) m.q a

def path' (a r : ℝ) (z : Pair I) :=
  ∑ i, speed r z i * m.grad a i (param r z)

theorem path_diff (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (z : Pair I) :
    HasDerivAt (fun t => m.path a t z) (m.path' a r z) r :=
  m.free_gradient a (fun b => param b z) r (speed r z) (fun _ => rfl) (param_diff hr z)

theorem path_bound (a : ℝ) {r C : ℝ} (hc : |r / √(1 - r ^ 2)| ≤ C) (z : Pair I) :
    ‖m.path' a r z‖ ≤ envelope C m.v z := by
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have h : |speed r z i| ≤ |z.1 i| + C * |z.2 i| := by
    unfold speed
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  exact mul_le_mul h (m.grad_bound a i _) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem path_meas (a r : ℝ) : Measurable (m.path a r) := by
  have := m.w_meas
  have hp := (param_law (I := I) r).measurable
  unfold path Covariance.free
  fun_prop

theorem path'_meas (a r : ℝ) : Measurable (m.path' a r) := by
  have := m.grad_cont a
  have hp := (param_law (I := I) r).measurable
  unfold path' speed
  fun_prop

theorem F_path (a r : ℝ) : m.F a r = ∫ z, m.path a r z ∂standard I := by
  have := m.w_meas
  exact integral_param r (f := fun z => Covariance.free (m.w z.1) (m.w z.2) m.q a)
    (by unfold Covariance.free; fun_prop)

theorem F_path_diff (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (m.F a) (∫ z, m.path' a r z ∂standard I) r := by
  let b := fun t : ℝ => |t / √(1 - t ^ 2)|
  let C := b r + 1
  have hc : ContinuousAt b r :=
    ((continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
      (Real.sqrt_pos.mpr (noise_pos hr)).ne')).abs
  have hS : {t | t ∈ Set.Ioo (0:ℝ) 1 ∧ b t < C} ∈ 𝓝 r :=
    Filter.inter_mem (Ioo_mem_nhds hr.1 hr.2)
      (hc.eventually (gt_mem_nhds (show b r < C from lt_add_one _)))
  have hi : Integrable (m.path a r) (standard I) :=
    .of_bound (m.path_meas a r).aestronglyMeasurable |a| (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact bound_point m.w m.w_nonneg m.w_total m.q m.q_bound a (param r z))
  rw [show m.F a = fun t => ∫ z, m.path a t z ∂standard I from funext (m.F_path a)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := m.path a) (F' := m.path' a)
    (bound := envelope C m.v) hS
    (Filter.Eventually.of_forall fun t => (m.path_meas a t).aestronglyMeasurable)
    hi (m.path'_meas a r).aestronglyMeasurable
    (ae_of_all _ fun z _ ht => m.path_bound a ht.2.le z) (env_int C m.v)
    (ae_of_all _ fun z _ ht => m.path_diff a ht.1 z)).2

theorem grad_int (a r : ℝ) (i : I) : Integrable (m.grad a i) (law r) :=
  .of_bound (m.grad_cont a i).aestronglyMeasurable (m.v * 3) (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact m.grad_bound a i z)

theorem grad_resid_int (a : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    Integrable (fun z => resid r i z * m.grad a i z) (law r) :=
  (resid_int hr i).mul_bdd (m.grad_cont a i).aestronglyMeasurable
    (c := m.v * 3) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact m.grad_bound a i z)

theorem grad_ibp [DecidableEq I] (a : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    (∫ z, resid r i z * m.grad a i z ∂law r) =
      (1 - r ^ 2) * (m.v * ∫ z, m.response a (fun _ => 1) i z ∂law r) := by
  rw [← integral_const_mul]
  exact ibp_left hr i _ _ (m.grad_diff a i) (m.grad_int a r i)
    ((m.response_int a r (h := fun _ => 1) (by intro; norm_num) i).const_mul m.v)
    (m.grad_resid_int a hr i)

theorem path'_integral [DecidableEq I] (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z, m.path' a r z ∂standard I) = m.v * ∫ z, m.K a (fun _ => 1) z ∂law r := by
  let g := fun z : Pair I => ∑ i, resid r i z * m.grad a i z
  have hm : Measurable g := by
    have ht := m.grad_cont a
    unfold g resid
    fun_prop
  have he : m.path' a r = fun z => (1 - r ^ 2)⁻¹ * g (param r z) := by
    funext z
    unfold path' g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [speed_resid hr]; ring
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  rw [he, integral_const_mul]
  have ht : (∫ z, g (param r z) ∂standard I) = ∫ z, g z ∂law r := (integral_param r hm).symm
  rw [ht]
  unfold g K
  rw [integral_finsetSum _ (fun i _ => m.grad_resid_int a hr' i),
    integral_finsetSum _ (fun i _ => m.response_int a r (h := fun _ => 1) (by intro; norm_num) i),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [m.grad_ibp a hr', inv_mul_cancel_left₀ (noise_pos hr).ne']

/-- The full derivative in `eq:differentiate`, with the expected replica moment expressed
via the thermal response in `K_plain`. -/
theorem correlation [DecidableEq I] (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (m.F a) (m.v ^ 2 * (m.moments a r).D / 2) r := by
  refine (m.F_path_diff a hr).congr_deriv ?_
  rw [m.path'_integral a hr]
  dsimp only [moments]
  have hv := m.hv
  field_simp

theorem corr_int [DecidableEq I] (a : ℝ) :
    IntervalIntegrable (deriv (m.F a)) volume 0 (1 / 2) := by
  have hc : Continuous (fun t => m.v * ∫ z, m.K a (fun _ => 1) z ∂law t) :=
    continuous_const.mul (m.E_K_cont a (h := fun _ => 1) (by intro; norm_num))
  have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [intervalIntegrable_iff, Set.uIoc_of_le hn]
  have hi := intervalIntegrable_iff.mp (hc.intervalIntegrable (μ := volume) 0 (1 / 2))
  rw [Set.uIoc_of_le hn] at hi
  refine hi.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
  exact (m.path'_integral a hr').symm.trans (m.F_path_diff a hr').deriv.symm

end Model
end
end SignedProof
