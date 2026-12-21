module

public import SignedCorrelation
@[expose] public section

/-!
# Signed finite Gaussian comparison

This module discharges every input of `Interpolation.gaussian_pair` for
the finite field model, including the diagonal endpoint. The only
assumptions of `signed` are those of `FiniteField.Signed`.
-/

namespace SignedProof

open GaussianPairLaw MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

namespace Model

variable (m : Model U I)

theorem F_cont (a : ℝ) : Continuous (m.F a) :=
  free_continuous m.w m.w_nonneg m.w_total m.q m.q_bound m.w_cont a

theorem first_cont (a : ℝ) : Continuous (Interpolation.first m.F a) := by
  rw [show Interpolation.first m.F a = fun t => ∫ z, slope m.w m.q a z ∂law t
    from funext (m.first_eq a)]
  refine continuous_law ?_ (slope_bound m.w m.w_nonneg m.w_total m.q m.q_bound a)
  have h := m.prob_cont a
  change Continuous fun z => Covariance.mean (m.P a z) (fun x => -Covariance.overlap m.q x)
  unfold Covariance.mean
  fun_prop

theorem second_cont (a : ℝ) : Continuous (Interpolation.second m.F a) := by
  rw [show Interpolation.second m.F a = fun t => ∫ z, curvature m.w m.q a z ∂law t
    from funext (m.second_eq a)]
  refine continuous_law ?_ (curvature_bound m.w m.w_nonneg m.w_total m.q m.q_bound a)
  have h := m.prob_cont a
  change Continuous fun z => Covariance.cov (m.P a z) (Covariance.overlap m.q)
    (Covariance.overlap m.q)
  unfold Covariance.cov Covariance.mean
  fun_prop

theorem first_bound (a r : ℝ) : |Interpolation.first m.F a r| ≤ 1 := by
  rw [m.first_eq]
  have h := integral_mono (m.slope_int a r).abs (integrable_const (1:ℝ))
    (slope_bound m.w m.w_nonneg m.w_total m.q m.q_bound a)
  have h' := abs_integral_le_integral_abs.trans h
  simpa using h'

theorem second_bound (a r : ℝ) : |Interpolation.second m.F a r| ≤ 2 := by
  rw [m.second_eq]
  have h := integral_mono (m.curvature_int a r).abs (integrable_const (2:ℝ))
    (curvature_bound m.w m.w_nonneg m.w_total m.q m.q_bound a)
  have h' := abs_integral_le_integral_abs.trans h
  simpa using h'

theorem avg_diff (a : ℝ) :
    HasDerivAt (Interpolation.avg m.F) (Interpolation.avg (Interpolation.first m.F) a) a :=
  Interpolation.avg_deriv_of_bound (fun t => (m.F_cont t).intervalIntegrable _ _)
    (fun t => (m.first_cont t).intervalIntegrable _ _) (fun t r _ => m.first_bound t r)
    (fun t r _ => (free_diff m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound t r).congr_deriv
      (m.first_eq t r).symm) a

theorem avg_diff' (a : ℝ) :
    HasDerivAt (Interpolation.avg (Interpolation.first m.F))
      (Interpolation.avg (Interpolation.second m.F) a) a :=
  Interpolation.avg_deriv_of_bound (fun t => (m.first_cont t).intervalIntegrable _ _)
    (fun t => (m.second_cont t).intervalIntegrable _ _) (fun t r _ => m.second_bound t r)
    (fun t r _ => (second_diff m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound t r).congr_deriv
      (m.second_eq t r).symm) a

/-- Instantiation of the analytic comparison. -/
theorem hypotheses [DecidableEq I] : Interpolation.Hypotheses m.v m.F m.moments where
  pos := m.hv
  bound := fun a ha r _ => (GaussianPairLaw.free_bound m.w m.w_meas m.w_nonneg m.w_total
    m.q m.q_bound a r).trans_eq (abs_of_nonneg ha)
  continuous := fun a _ => (m.F_cont a).continuousOn
  sign := by
    intro a ha r _
    dsimp only [moments]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos (m.K_sign ha.1))) m.hv.le
  corr := fun a _ _ hr => m.correlation a hr
  data := fun _ ha _ hr => m.data ha hr
  intCorr := fun a _ => m.corr_int a
  intSecond := fun a _ => (m.second_cont a).intervalIntegrable _ _
  initial := fun _ hr => zero_slope m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound
    ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩ m.A m.q_dot
  intInitial := (m.first_cont 0).intervalIntegrable _ _
  diffAvg := fun a _ => m.avg_diff a
  diffFirst := fun a _ => m.avg_diff' a

theorem diagonal (a : ℝ) :
    m.F a 1 = ∫ x, Covariance.free (m.w x) (m.w x) m.q a ∂FiniteField.std I := by
  let f := fun x => Covariance.free (m.w x) (m.w x) m.q a
  have h := m.w_meas
  have hm : Measurable f := by unfold f Covariance.free; fun_prop
  have hfst : MeasurePreserving (@Prod.fst (Space I) (Space I)) (standard I) (centered 1) :=
    measurePreserving_fst
  have he := integral_map (μ := standard I) hfst.measurable.aemeasurable (f := f)
    hm.aestronglyMeasurable
  rw [hfst.map_eq] at he
  rw [m.F_path a 1]
  refine Eq.trans ?_ he.symm
  simp only [path, param, one_smul, one_pow, sub_self, sqrt_zero, zero_smul, add_zero, f]

end Model

/-- `eq:log` for the finite standard Gaussian field and every normalized
nonnegative prior, including labels of mass zero. -/
theorem signed : FiniteField.Signed := by
  intro U I _ _ _ p A hp ht hA v a hv ha
  let m : Model U I := ⟨p, A, v, hp, ht, hA, hv⟩
  have h := Interpolation.gaussian_pair m.hypotheses ha
  rw [m.diagonal] at h
  exact h

end
end SignedProof
