module

public import PowerTiltModel
public import Signed
@[expose] public section

/-! # Signed lower bound at every center and the finite-image power law -/

namespace PowerTilt
open GaussianPairLaw MeasureTheory Real SignedProof
open FiniteField (std)
noncomputable section
variable {U I : Type} [Fintype U] [Fintype I]

theorem soft_upper {v b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ v) (a t : ℝ) :
    soft v a t ≤ exp (-b*a) * exp (-b*t) := by
  rw [soft, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hb' (le_max_right (t+a) 0),
    mul_le_mul_of_nonneg_left (le_max_left (t+a) 0) hb]

variable (m : Model U I)

theorem log_upper {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ m.v) (x : Space I) :
    log (mass m a x) ≤ -b*a + Covariance.free (m.w x) (m.w x) m.q b := by
  let S := ∑ u, ∑ w, m.w x u * m.w x w * exp (-b*m.q u w)
  have hp := (exp_pos _).trans_le (mass_range m a ha x).1
  have hle : mass m a x ≤ exp (-b*a) * S := by
    unfold mass FiniteField.pair Covariance.mean S
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hh := mul_le_mul_of_nonneg_left (soft_upper hb hb' a (m.q u w))
      (mul_nonneg (m.w_nonneg x u) (m.w_nonneg x w))
    exact hh.trans_eq (by ring)
  have hs : 0 < S := pos_of_mul_pos_right (hp.trans_le hle) (exp_pos _).le
  have h := log_le_log hp hle
  rw [log_mul (exp_pos _).ne' hs.ne', log_exp] at h
  exact h

theorem shifted (r : ℝ) (x y : Space I) :
    m.w (param r (x,y)).2 =
      FiniteField.tilt (m.w (r • x)) m.A (m.v * √(1-r^2)) y := by
  have h (u : U) : Covariance.ray (m.w (r • x)) (m.dot y) (m.v * √(1-r^2)) u =
      Covariance.ray m.p (m.dot (param r (x,y)).2) m.v u / m.B (r • x) := by
    change (m.p u * exp (m.v * m.dot (r • x) u) / m.B (r • x)) * _ = _
    have he : m.dot (param r (x,y)).2 u = m.dot (r • x) u + √(1-r^2) * m.dot y u := by
      simp only [Model.dot, param, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [Covariance.ray, he, mul_add, exp_add, ← mul_assoc m.v (√(1-r^2))]
    ring
  have ht : Covariance.norm (m.w (r • x)) (m.dot y) (m.v * √(1-r^2)) =
      m.B (param r (x,y)).2 / m.B (r • x) := by
    unfold Covariance.norm
    simp only [h, ← Finset.sum_div]
    rfl
  funext u
  change _ = Covariance.law (m.w (r • x)) (m.dot y) (m.v * √(1-r^2)) u
  rw [Covariance.law, ht, h, div_div_div_cancel_right₀ (m.B_pos _).ne']
  rfl

theorem signed_shift [DecidableEq I] {r b : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : 0 ≤ b) (x : Space I) :
    let F := fun y => Covariance.free (m.w (param r (x,y)).2) (m.w (param r (x,y)).2) m.q b
    Integrable F (std I) ∧ (∫ y, F y ∂std I) ≤ 12*b^2/(m.v * √(1-r^2)) := by
  dsimp only
  constructor
  · have hw := m.w_cont
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold Covariance.free param; fun_prop) b
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact Covariance.free_bound (m.w_nonneg _) (m.w_total _) (m.w_nonneg _) (m.w_total _)
      m.q m.q_bound hb
  · simp_rw [shifted]
    exact SignedProof.signed _ m.A (m.w_nonneg _) (m.w_total _) m.hA
      (mul_pos m.hv (sqrt_pos.mpr (noise_pos hr))) hb

theorem floor_bound [DecidableEq I] {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : Space I) :
    a^2 / 192 ≤ (model m a ha').Z r x := by
  let l₀ := m.v * √(1-r^2)
  let b := a*l₀/24
  have hv := m.hv
  have hs := sqrt_pos.mpr (noise_pos hr)
  have hl : 0 < l₀ := mul_pos hv hs
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ m.v := by
    have ht : √(1-r^2) ≤ 1 := (sqrt_le_iff).mpr ⟨by norm_num, (by nlinarith)⟩
    have hq : l₀ ≤ m.v := mul_le_of_le_one_right hv.le ht
    unfold b
    linarith [mul_le_of_le_one_left hl.le ha']
  let N := model m a ha'
  obtain ⟨hi,h⟩ := signed_shift m hr hb x
  have hu := integral_mono ((N.mean_int r x).const_mul (-(4*m.v)))
    ((integrable_const (-b*a)).add hi) (fun y => by
      change -(4*m.v)*N.g (param r (x,y)).2 ≤ -b*a + _
      unfold N
      rw [model_eq, mul_div_cancel₀ _ (by linarith : -(4*m.v) ≠ 0)]
      exact log_upper m ha' hb hb' _)
  change (∫ y, -(4*m.v)*N.g (param r (x,y)).2 ∂std I) ≤
    (∫ y, -b*a + Covariance.free (m.w (param r (x,y)).2)
      (m.w (param r (x,y)).2) m.q b ∂std I) at hu
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
    probReal_univ, one_smul] at hu
  have he : -b*a + 12*b^2/l₀ = -(a^2 * l₀ / 48) := by unfold b; field_simp; ring
  have hh : -(4*m.v)*N.mean r x ≤ -(a^2 * l₀ / 48) :=
    hu.trans ((add_le_add le_rfl h).trans_eq he)
  change _ ≤ (√(1-r^2))⁻¹ * N.mean r x
  rw [le_inv_mul_iff₀ hs]
  apply le_of_mul_le_mul_left _ hv
  unfold l₀ at hh
  linarith

theorem finite_power [DecidableEq I] {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hv : 1 ≤ m.v) :
    (∫ x, mass m a x ∂std I) ≤ 20 * m.v ^ (-(a^2/1920)) := by
  have h := (model m a ha').power hv (by positivity : 0 ≤ a^2/192) (by nlinarith)
    (floor_bound m ha ha')
  simp_rw [model_tail, show a^2/192/10 = a^2/1920 by ring] at h
  exact h

end
end PowerTilt
