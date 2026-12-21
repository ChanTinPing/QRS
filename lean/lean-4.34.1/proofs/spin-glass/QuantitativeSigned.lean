module

public import QuantitativeSignedIBP
public import QuantitativeSignedShift
@[expose] public section

/-! # Signed moment estimates with the actual negative part

The identities (5), (6), (9) and (10) are in `QuantitativeSignedIBP`.
The conditional statements (7) and (8) are in `QuantitativeSignedShift`.
Here we average the conditional estimate and assemble the differential
inequality using only expectations of the stated observables.
-/

namespace QuantitativeSigned
open GaussianPairLaw SignedProof MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I] (m : Model U I) {a r : ℝ}

theorem moment (ha : 0 ≤ a) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) :
    Integrable (m.E a r) (law r) ∧ (∫ z, m.E a r z ∂law r) ≤ √(exp 1) := by
  refine bound_left (Set.Ico_subset_Icc_self hr) ?_ ?_ (fun Y => (translate m a hr Y).1)
    (conditional_bound m ha hr hk)
  · have hp := m.prob_cont a
    unfold Model.E Covariance.mean Model.T Model.resid
    fun_prop
  · exact fun z => Finset.sum_nonneg fun s _ => mul_nonneg (m.pos a z s) (exp_pos _).le

theorem negZ_nonneg (a r : ℝ) (z : Pair I) : 0 ≤ negZ m a r z :=
  Finset.sum_nonneg fun s _ => mul_nonneg (m.pos a z s) (le_max_right _ _)

theorem negZ_le (a r : ℝ) (z : Pair I) : negZ m a r z ≤ m.E a r z + m.E a r z.swap := by
  unfold Model.E negZ
  rw [m.mean_swap]
  simp only [Covariance.mean, ← Finset.sum_add_distrib, Prod.snd_swap, ← mul_add]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (m.pos a z s)
  apply max_le
  · unfold Z
    linarith only [add_one_le_exp (m.T r z s.2), add_one_le_exp (m.T r z.swap s.1)]
  · exact add_nonneg (exp_pos _).le (exp_pos _).le

/-- Actual negative part of the two-sided residual in the joint thermal law. -/
theorem negative_part (ha : 0 ≤ a) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) :
    Integrable (negZ m a r) (law r) ∧ (∫ z, negZ m a r z ∂law r) ≤ 2 * √(exp 1) := by
  obtain ⟨hi, he⟩ := moment m ha hr hk
  obtain ⟨hj, hj'⟩ := swapped (Set.Ico_subset_Icc_self hr) hi
  have hm : Continuous (negZ m a r) := by
    have hp := m.prob_cont a
    unfold negZ Covariance.mean Z Model.T Model.resid
    fun_prop
  have h : Integrable (negZ m a r) (law r) := by
    refine (hi.add hj).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (negZ_nonneg m a r z)]
    exact negZ_le m a r z
  refine ⟨h, (integral_mono h (hi.add hj) (negZ_le m a r)).trans ?_⟩
  simp only [Pi.add_apply, integral_add hi hj, hj', two_mul]
  exact add_le_add he he

theorem weighted_le (a r : ℝ) (z : Pair I) :
    phiZ m a r z ≤ 2 * zMean m a r z + 2 * negZ m a r z := by
  simp only [phiZ, zMean, negZ, Covariance.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h : m.phi s * Z m r z s ≤ 2 * Z m r z s + 2 * max (-Z m r z s) 0 := by
    rcases le_total 0 (Z m r z s) with hp | hp
    · linarith only [mul_le_mul_of_nonneg_right (m.phi_bound s).2 hp,
        le_max_right (-Z m r z s) 0]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (m.phi_bound s).1 hp,
        le_max_left (-Z m r z s) 0]
  convert mul_le_mul_of_nonneg_left h (m.pos a z s) using 1
  ring

theorem residual_comparison (ha : 0 ≤ a) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) :
    (∫ z, phiZ m a r z ∂law r) ≤
      2 * (∫ z, zMean m a r z ∂law r) + 2 * ∫ z, negZ m a r z ∂law r := by
  have hi := (ibp m a (Set.Ico_subset_Icc_self hr)).1
  have hj := (negative_part m ha hr hk).1
  have hb := integral_mono (weighted m a hr).1 ((hi.const_mul 2).add (hj.const_mul 2))
    (weighted_le m a r)
  simp only [Pi.add_apply, integral_add (hi.const_mul 2) (hj.const_mul 2),
    integral_const_mul] at hb
  exact hb

/-- Each component is a real integral, including `negZ`. -/
def moments (a r : ℝ) : Interpolation.Moments where
  D := ∫ z, m.plain a z ∂law r
  weightedD := ∫ z, m.wt a z ∂law r
  Z := ∫ z, zMean m a r z ∂law r
  negZ := ∫ z, negZ m a r z ∂law r
  phiZ := ∫ z, phiZ m a r z ∂law r

theorem data (ha : 0 ≤ a) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) :
    Interpolation.LocalData m.v r (Interpolation.second m.F a r) (moments m a r) :=
  ⟨integral_nonpos (m.wt_sign ha), (negative_part m ha hr hk).2,
    residual_comparison m ha hr hk, (ibp m a (Set.Ico_subset_Icc_self hr)).2,
    (weighted m a hr).2.1.trans (weighted m a hr).2.2⟩

theorem differential (ha : a ∈ Set.Icc 0 (m.v / 2)) (hr : r ∈ Set.Ioc (0 : ℝ) (1/2)) :
    deriv (deriv (fun t => m.F t r)) a ≤
      (-4 / m.v ^ 2) * deriv (m.F a) r + 16 * √(exp 1) / (3 * m.v) := by
  have hk : a < m.v * (1 - r ^ 2) := by
    have ht : 1/2 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    linarith only [ha.2, mul_lt_mul_of_pos_left ht m.hv]
  have hr' : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
  exact Interpolation.pointwise m.hv (Set.Ioc_subset_Icc_self hr)
    (differentiate m ha.1 hr').1.deriv (data m ha.1 (Set.Ioo_subset_Ico_self hr') hk)

end
end QuantitativeSigned
