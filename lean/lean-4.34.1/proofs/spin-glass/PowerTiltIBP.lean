module

public import PowerTiltPath
@[expose] public section

/-!
# Conditional Gaussian integration by parts

The derivative of the original function is evaluated at the second
field. Differentiation at fixed second field therefore only acts on
the conditional mean and uses no second derivative of the original
function.
-/

namespace PowerTilt.Smooth
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] (m : Smooth I)

def pay (r : ℝ) (i : I) (z : Pair I) := df (m.Z r z.1) * m.d z.2 i
def response (r : ℝ) (i : I) (z : Pair I) :=
  (ddf (m.Z r z.1) * (scale r * (r * m.D r z.1 i))) * m.d z.2 i

theorem pay_meas (r : ℝ) (i : I) : Measurable (m.pay r i) :=
  (continuous_df.measurable.comp ((m.Z_meas r).comp measurable_fst)).mul
    ((measurable_pi_apply i).comp (m.dcont.measurable.comp measurable_snd))

theorem pay_bound (r : ℝ) (i : I) (z : Pair I) : ‖m.pay r i z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, pay, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.coord _ _)).trans (df_bound (m.Z_nonneg _ _))

theorem pay_resid {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) :
    Integrable (fun z => Model.resid r i z * m.pay r i z) (law r) :=
  (Model.resid_int hr i).mul_bdd (m.pay_meas r i).aestronglyMeasurable
    (c := 1) (ae_of_all _ (m.pay_bound r i))

theorem response_int (r : ℝ) (i : I) : Integrable (m.response r i) (law r) := by
  have hm : Measurable (m.response r i) := by
    exact ((continuous_ddf.measurable.comp ((m.Z_meas r).comp measurable_fst)).mul
      (measurable_const.mul (measurable_const.mul
        ((m.D_meas r i).comp measurable_fst)))).mul
        ((measurable_pi_apply i).comp (m.dcont.measurable.comp measurable_snd))
  apply Integrable.of_bound hm.aestronglyMeasurable (|scale r| * |r|)
  refine ae_of_all _ fun z => ?_
  simp only [Real.norm_eq_abs, response, abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (m.coord _ _)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) (ddf_bound (m.Z_nonneg _ _))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (m.D_bound _ _ _)) (abs_nonneg _)

def J (r : ℝ) (z : Pair I) := ∑ i, Model.resid r i z * m.pay r i z
def K (r : ℝ) (z : Pair I) := ∑ i, m.response r i z

theorem K_int (r : ℝ) : Integrable (m.K r) (law r) :=
  integrable_finsetSum _ fun i _ => m.response_int r i

theorem K_eq (r : ℝ) (z : Pair I) :
    m.K r z = scale r * r * ddf (m.Z r z.1) * ∑ i, m.D r z.1 i * m.d z.2 i := by
  rw [K, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold response; ring

theorem J_ibp [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (∫ z, m.J r z ∂law r) = (1-r^2) * ∫ z, m.K r z ∂law r := by
  unfold J K
  rw [integral_finsetSum _ (fun i _ => m.pay_resid hr i),
    integral_finsetSum _ (fun i _ => m.response_int r i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ibp_left hr i (m.pay r i) (m.response r i) ?_
    (Integrable.of_bound (m.pay_meas r i).aestronglyMeasurable 1
      (ae_of_all _ (m.pay_bound r i))) (m.response_int r i) (m.pay_resid hr i)
  intro y x t
  exact ((df_diff (m.Z r (Function.update x i t))).comp_of_eq t (m.Z_deriv r x i t) rfl).mul_const (m.d y i)

theorem T_ibp [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (∫ x, df (m.Z r x) * m.T r x ∂std I) = ∫ z, m.K r z ∂law r := by
  let W (z : Pair I) := m.L r z * df (m.Z r z.1)
  have hw : Integrable W (standard I) := (m.L_int r).mul_bdd
    (continuous_df.measurable.comp ((m.Z_meas r).comp measurable_fst)).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact df_bound (m.Z_nonneg _ _))
  have hJ : Measurable (m.J r) := by
    have hm := m.pay_meas r
    unfold J Model.resid
    fun_prop
  calc
    _ = ∫ z, W z ∂standard I := by
      rw [integral_prod W hw]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold W T
      dsimp only
      rw [integral_mul_const, mul_comm]
      rfl
    _ = (∫ z, m.J r z ∂law r) / (1-r^2) := by
      rw [integral_param r hJ, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      unfold W L J
      dsimp only
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [speed_resid hr, pay]
      change _ = _ * (df (m.Z r z.1) * _) / _
      ring
    _ = _ := by
      rw [m.J_ibp (Set.Ioo_subset_Icc_self hr), mul_div_cancel_left₀ _ (noise_pos hr).ne']

end
end PowerTilt.Smooth
