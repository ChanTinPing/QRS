module

public import SignedThermal
public import Interpolation
@[expose] public section

/-!
# Conditional exponential moment and residual integration by parts

A single orientation suffices. The other orientation has the same expectation
by exchangeability. We combine them in the weighted covariance identity.
-/

namespace SignedProof

open GaussianPairLaw MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

namespace Model

variable (m : Model U I)

def resid (r : ℝ) (i : I) (z : Pair I) := z.1 i - r * z.2 i
def J (a r : ℝ) (h : U × U → ℝ) (z : Pair I) := ∑ i, resid r i z * m.pay a h i z
def T (r : ℝ) (z : Pair I) (j : U) := ∑ i, resid r i z * m.A j i
def E (a r : ℝ) (z : Pair I) := Covariance.mean (m.P a z) (fun s => exp (m.T r z s.2))

theorem marginal_eq (a : ℝ) (z : Pair I) (j : U) :
    GaussianMeasure.marginal m.p m.p m.A 0 (m.dot z.2) m.q m.v a j z.1 =
      ∑ u, m.P a z (u, j) := by
  have he (k : U) :
      GaussianMeasure.total m.p m.p m.A 0 (m.dot z.2) m.q m.v a k z.1 =
        ∑ u, m.raw a z (u, k) := by
    simp only [GaussianMeasure.total, GaussianShift.mass, GaussianMeasure.field,
      Pi.zero_apply, zero_add, zero_mul, add_zero, raw, dot]
  have htot : ∑ k, GaussianMeasure.total m.p m.p m.A 0 (m.dot z.2) m.q m.v a k z.1 =
      m.total a z := by
    simp_rw [he]
    unfold total
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  unfold GaussianMeasure.marginal
  rw [htot, he]
  simp_rw [m.prob]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem E_moment {r a : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1/2))
    (ha : a ∈ Set.Icc 0 (m.v / 2)) :
    Integrable (m.E a r) (law r) ∧ (∫ z, m.E a r z ∂law r) ≤ √(exp 1) := by
  have he := joint_moment m.hp m.ht m.hp m.ht m.A m.A 0 m.dot
    (fun j => by unfold dot; fun_prop) m.q (fun _ _ => rfl) hr m.hA m.hv ha.1 ha.2
  have hfun : m.E a r = fun z => ∑ j, exp (∑ i, m.A j i * (z.1 i - r * z.2 i)) *
      GaussianMeasure.marginal m.p m.p m.A 0 (m.dot z.2) m.q m.v a j z.1 := by
    funext z
    unfold E Covariance.mean
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ht : m.T r z j = ∑ i, m.A j i * (z.1 i - r * z.2 i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    dsimp only
    rw [m.marginal_eq, ← Finset.sum_mul, ht, mul_comm]
  rw [hfun]
  exact he

theorem J_eq (a r : ℝ) (h : U × U → ℝ) (z : Pair I) :
    m.J a r h z = Covariance.mean (m.P a z) (fun s => h s * m.T r z s.2) := by
  unfold J pay Covariance.mean obs T
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem phi_bound (s : U × U) : m.phi s ∈ Set.Icc (0 : ℝ) 2 := by
  have h := abs_le.mp (m.q_bound s.1 s.2)
  unfold phi
  constructor <;> linarith

theorem J_weighted (a r : ℝ) (z : Pair I) :
    2 * m.J a r (fun _ => 1) z ≤ m.J a r m.phi z + 2 * m.E a r z := by
  rw [m.J_eq, m.J_eq]
  simp only [E, Covariance.mean, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have ht : 2 * m.T r z s.2 ≤ m.phi s * m.T r z s.2 + 2 * exp (m.T r z s.2) := by
    rcases le_total 0 (m.T r z s.2) with hs | hs
    · linarith [mul_nonneg (m.phi_bound s).1 hs, add_one_le_exp (m.T r z s.2)]
    · linarith [mul_le_mul_of_nonpos_right (m.phi_bound s).2 hs, exp_pos (m.T r z s.2)]
  convert mul_le_mul_of_nonneg_left ht (m.pos a z s) using 1 <;> ring

theorem resid_int {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    Integrable (resid r i) (law r) := by
  have h : Integrable (fun x : Space I => x i) (centered 1) :=
    (measurePreserving_eval (fun _ : I => ProbabilityTheory.gaussianReal 0 1) i).integrable_comp_of_integrable
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by simp))
  have hf : MeasurePreserving (@Prod.fst (Space I) (Space I)) (law r) (centered 1) :=
    ⟨measurable_fst, fst_law r⟩
  have hg : MeasurePreserving (@Prod.snd (Space I) (Space I)) (law r) (centered 1) :=
    ⟨measurable_snd, snd_law hr⟩
  exact (hf.integrable_comp_of_integrable h).sub ((hg.integrable_comp_of_integrable h).const_mul r)

theorem response_int (a r : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) (i : I) :
    Integrable (m.response a h i) (law r) :=
  .of_bound (m.response_cont a h i).aestronglyMeasurable (4 * m.v)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact m.response_bound a hh i z)

theorem K_int (a r : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) :
    Integrable (m.K a h) (law r) :=
  integrable_finsetSum _ fun i _ => m.response_int a r hh i

theorem K_cont (a : ℝ) (h : U × U → ℝ) : Continuous (m.K a h) :=
  continuous_finsetSum _ fun i _ => m.response_cont a h i

theorem K_bound (a : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) (z : Pair I) :
    |m.K a h z| ≤ ∑ _ : I, 4 * m.v :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => m.response_bound a hh i z)

theorem E_K_cont (a : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) :
    Continuous (fun r => ∫ z, m.K a h z ∂law r) :=
  continuous_law (m.K_cont a h) (m.K_bound a hh)

theorem pay_int (a r : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) (i : I) :
    Integrable (m.pay a h i) (law r) :=
  .of_bound (m.pay_cont a h i).aestronglyMeasurable 2
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact m.pay_bound a hh i z)

theorem pay_resid_int (a : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) (i : I) :
    Integrable (fun z => resid r i z * m.pay a h i z) (law r) :=
  (resid_int hr i).mul_bdd (m.pay_cont a h i).aestronglyMeasurable
    (c := 2) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact m.pay_bound a hh i z)

theorem J_int (a : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) : Integrable (m.J a r h) (law r) :=
  integrable_finsetSum _ fun i _ => m.pay_resid_int a hr hh i

theorem J_ibp [DecidableEq I] (a : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2) :
    (∫ z, m.J a r h z ∂law r) = (1 - r ^ 2) * ∫ z, m.K a h z ∂law r := by
  unfold J K
  rw [integral_finsetSum _ (fun i _ => m.pay_resid_int a hr hh i),
    integral_finsetSum _ (fun i _ => m.response_int a r hh i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => ibp_left hr i _ _ (m.pay_diff a h i)
    (m.pay_int a r hh i) (m.response_int a r hh i) (m.pay_resid_int a hr hh i)

theorem phi_abs (s : U × U) : |m.phi s| ≤ 2 := by
  rw [abs_of_nonneg (m.phi_bound s).1]
  exact (m.phi_bound s).2

theorem K_sign {a : ℝ} (ha : 0 ≤ a) (z : Pair I) :
    m.K a (fun _ => 1) z ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ m.hv
  rw [m.K_plain]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (m.plain_sign ha _)) (by norm_num)

theorem signed_J [DecidableEq I] {r a : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1/2))
    (ha : a ∈ Set.Icc 0 (m.v / 2)) :
    2 * ((1 - r ^ 2) * ∫ z, m.K a (fun _ => 1) z ∂law r) ≤
      (1 - r ^ 2) * (∫ z, m.K a m.phi z ∂law r) + 2 * √(exp 1) := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hu : ∀ _ : U × U, |(1:ℝ)| ≤ 2 := by intro; norm_num
  obtain ⟨hi, he⟩ := m.E_moment hr ha
  have ht := integral_mono ((m.J_int a hr' (h := fun _ => 1) hu).const_mul (2:ℝ))
    ((m.J_int a hr' m.phi_abs).add (hi.const_mul (2:ℝ))) (m.J_weighted a r)
  simp only [Pi.add_apply, integral_add (m.J_int a hr' m.phi_abs) (hi.const_mul (2:ℝ)),
    integral_const_mul, m.J_ibp a hr' (h := fun _ => 1) hu, m.J_ibp a hr' m.phi_abs] at ht
  linarith

theorem first_eq (a r : ℝ) :
    Interpolation.first m.F a r = ∫ z, slope m.w m.q a z ∂law r :=
  (free_diff m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound a r).deriv

theorem second_eq (a r : ℝ) :
    Interpolation.second m.F a r = ∫ z, curvature m.w m.q a z ∂law r :=
  (second_diff m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound a r).deriv

theorem slope_int (a r : ℝ) : Integrable (slope m.w m.q a) (law r) :=
  .of_bound (measurable_slope m.w m.w_meas m.q a).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact slope_bound m.w m.w_nonneg m.w_total m.q m.q_bound a z)

theorem curvature_int (a r : ℝ) : Integrable (curvature m.w m.q a) (law r) :=
  .of_bound (measurable_curvature m.w m.w_meas m.q a).aestronglyMeasurable 2
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact curvature_bound m.w m.w_nonneg m.w_total m.q m.q_bound a z)

theorem weighted_sign {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    m.v * Interpolation.second m.F a r + 2 * (∫ z, m.K a m.phi z ∂law r) ≤ 0 := by
  have h := m.K_int a r m.phi_abs
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I) (law r) (law r) :=
    ⟨measurable_swap, swap_law hr⟩
  have hi : Integrable (fun z => m.K a m.phi z.swap) (law r) :=
    hs.integrable_comp_of_integrable h
  have he : (∫ z, m.K a m.phi z.swap ∂law r) = ∫ z, m.K a m.phi z ∂law r := by
    have hx := integral_map hs.measurable.aemeasurable (f := m.K a m.phi)
      (by rw [hs.map_eq]; exact h.aestronglyMeasurable)
    rw [hs.map_eq] at hx
    exact hx.symm
  have hpt (z : Pair I) : m.v * curvature m.w m.q a z +
      (m.K a m.phi z + m.K a m.phi z.swap) ≤ 0 := by
    nlinarith only [m.K_weighted a z, mul_nonpos_of_nonneg_of_nonpos m.hv.le (m.wt_sign ha z)]
  have hh := integral_nonpos (μ := law r) (f := fun z => m.v * curvature m.w m.q a z +
    (m.K a m.phi z + m.K a m.phi z.swap)) hpt
  rw [integral_add ((m.curvature_int a r).const_mul m.v) (show Integrable (fun z => m.K a m.phi z + m.K a m.phi z.swap) (law r) from h.add hi), integral_const_mul,
    integral_add h hi, he, ← m.second_eq] at hh
  linarith

/-- The two signed replica moments are expressed through the integrated
thermal responses using the identities in `SignedThermal`. The negative
part enters only through its upper bound, recorded in the `negZ` field. -/
def moments (a r : ℝ) : Interpolation.Moments :=
  let u := ∫ z, m.K a (fun _ => 1) z ∂law r
  let w := ∫ z, m.K a m.phi z ∂law r
  ⟨2 * u / m.v, 2 * (m.v * Interpolation.second m.F a r + 2 * w) / m.v,
    -2 * ((1 - r ^ 2) * u), 2 * √(exp 1), -2 * ((1 - r ^ 2) * w)⟩

theorem data [DecidableEq I] {a r : ℝ} (ha : a ∈ Set.Icc 0 (m.v / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) (1/2)) :
    Interpolation.LocalData m.v r (Interpolation.second m.F a r) (m.moments a r) := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩
  have hp := m.hv
  have hs : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  constructor <;> dsimp only [moments]
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (m.weighted_sign ha.1 hr')) hp.le
  · exact le_rfl
  · linarith only [m.signed_J (Set.Ioo_subset_Icc_self hr) ha]
  · field_simp
  · field_simp
    ring

end Model
end
end SignedProof
