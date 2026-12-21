module

public import SharpHotPoincare
public import TiltFluctuation
public import Signed
@[expose] public section

/-!
# Mean absolute fluctuations with the Gaussian Poincaré constant

Normalize the range and the gradient simultaneously, then undo the
normalization after applying the variance inequality.
-/

namespace QuantitativeTilt
open MeasureTheory Real FiniteField SignedProof PowerTilt
noncomputable section

variable {I U : Type} [Fintype I] [Fintype U]

theorem fluctuation [DecidableEq I] (F : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ)
    (hF : Continuous F) (hd : Continuous d) (hB : ∀ x, |F x| ≤ 1)
    (hD : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
        HasDerivAt (fun s => F (x s)) (∑ i, d (x t) i * y i) t)
    {C : ℝ} (hC : 0 < C) (hc : ∀ x, ∑ i, (d x i)^2 ≤ C^2) :
    (∫ x, |F x - ∫ y, F y ∂std I| ∂std I) ≤ C := by
  let K := 2+C
  let b := C/K
  have hp : 0 < K := by unfold K; positivity
  have hb : 0 < b := by unfold b; positivity
  let M : Smooth I := {
    g := fun x => (F x + 1)/K
    d := fun x i => d x i / K
    cont := by fun_prop
    dcont := by fun_prop
    range := fun x => by
      have hh := abs_le.mp (hB x)
      exact ⟨div_nonneg (by linarith [hh.1]) hp.le,
        (div_le_iff₀ hp).mpr (by unfold K; linarith [hh.2])⟩
    unit := fun x => by
      simp only [div_pow, ← Finset.sum_div]
      rw [div_le_iff₀ (sq_pos_of_pos hp)]
      unfold K
      nlinarith [hc x]
    diff := fun x t y hy => by
      refine (((hD x t y hy).add_const 1).div_const K).congr_deriv ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  have hu : (∫ x, SharpHot.energy M x ∂std I) ≤ b^2 := by
    refine (integral_mono (SharpHot.energy_int M) (integrable_const (b^2)) ?_).trans_eq (by simp)
    intro x
    simp only [SharpHot.energy, M, b, div_pow, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hc x) (sq_nonneg _)
  let a := ∫ x, M.g x ∂std I
  have hi : Integrable M.g (std I) := Integrable.of_bound M.cont.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact SharpHot.g_bound M x)
  have hj : Integrable (fun x => M.g x ^ 2) (std I) := Integrable.of_bound
    (M.cont.pow 2).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (SharpHot.g_bound M x))
  have h₁ : Integrable (fun x => |M.g x - a|) (std I) := (hi.sub (integrable_const _)).abs
  have h₂ : Integrable (fun x => M.g x ^ 2 - (2*a)*M.g x) (std I) :=
    hj.sub (hi.const_mul (2*a))
  have h₃ : (∫ x, 2*b * |M.g x-a| ∂std I) ≤
      ∫ x, (M.g x ^ 2 - (2*a)*M.g x) + (a^2+b^2) ∂std I := by
    refine integral_mono (h₁.const_mul _) (h₂.add (integrable_const _)) (fun x => ?_)
    change 2*b * |M.g x-a| ≤ (M.g x ^ 2 - (2*a)*M.g x) + (a^2+b^2)
    nlinarith [sq_nonneg (|M.g x-a| - b),sq_abs (M.g x-a)]
  rw [integral_const_mul, integral_add h₂ (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_sub hj (hi.const_mul _), integral_const_mul] at h₃
  have h₄ : (∫ x, |M.g x-a| ∂std I) ≤ b := by
    apply le_of_mul_le_mul_left _ hb
    unfold a at h₃ ⊢
    linarith [(SharpHot.poincare M).trans hu]
  have hi' : Integrable F (std I) := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have ha : a = ((∫ y, F y ∂std I)+1)/K := by
    change (∫ x, (F x + 1)/K ∂std I) = _
    rw [integral_div, integral_add hi' (integrable_const _), integral_const, probReal_univ, one_smul]
  have he (x : I → ℝ) : |F x - ∫ y, F y ∂std I| = K*|M.g x-a| := by
    rw [show K*|M.g x-a| = |K*(M.g x-a)| by rw [abs_mul, abs_of_pos hp],ha]
    congr 1
    simp only [M]
    field_simp
    ring
  simp_rw [he, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h₄ hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem pressure_limit [DecidableEq I] (m : Model U I) {a : ℝ} (ha : 0 < a) :
    (∫ x, |pressure m a x - ∫ y, pressure m a y ∂std I| ∂std I) ≤ 4*m.v/a := by
  have hc : Continuous (pressure m a) := by
    rw [show pressure m a = _ from funext (pressure_formula m a)]
    have ht : Continuous (fun x => m.total a (x,x)) := by
      unfold Model.total Model.raw Model.dot
      fun_prop
    have hb : Continuous m.B := by
      unfold Model.B Covariance.norm Covariance.ray Model.dot
      fun_prop
    have h := hb.log (fun x => (m.B_pos x).ne')
    exact (((ht.log (fun x => (m.total_pos a (x,x)).ne')).sub h).sub h).div_const _
  refine fluctuation (pressure m a) (pressureGrad m a) hc (pressureGrad_cont m a)
    ?_ (pressure_diff m a) (div_pos (mul_pos (by norm_num) m.hv) ha) (pressureGrad_bound m a)
  intro x
  rw [pressure, abs_div, abs_of_pos ha, div_le_one ha]
  exact Covariance.free_bound (m.w_nonneg _) (m.w_total _) (m.w_nonneg _) (m.w_total _)
    m.q m.q_bound ha.le

end
end QuantitativeTilt
