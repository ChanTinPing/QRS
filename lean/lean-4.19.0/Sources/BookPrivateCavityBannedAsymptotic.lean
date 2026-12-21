module

public import BookPrivateCavityBannedSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics

/-- Uniformly over retained/disabled tables containing at most a small
power of n incidences in any resource row, the Duhamel loss is negligible
at the same cavity radius as the unrestricted generator. -/
theorem eventually_banned_scalar_stability {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ D S P δ J : ℝ,
       x^a ≤ D → 0 ≤ S → S ≤ x^(a/16) → 0 ≤ P → P ≤ x^(a/16) →
       0 ≤ δ → δ ≤ x^(-a) → 0 ≤ J → J ≤ x^(a/4) →
       let d := δ+J/D
       let r := x^(-a/4)
       let Q := P*Real.exp (P*S*(2*J/D))
       0 ≤ d ∧ d ≤ 1/2 ∧ 0 ≤ Q ∧ Q ≤ Real.exp 1*x^(a/16) ∧
       Q*S*(d+2*(3*(8*S/D)+400*r^2))+8*S/D < r := by
  have hU := (tendsto_rpow_atTop (show 0 < a/2 by linarith)).eventually_ge_atTop 4
  have hV := (tendsto_rpow_atTop (show 0 < 5*a/8 by linarith)).eventually_ge_atTop 2
  have hW := (tendsto_rpow_atTop (show 0 < a/8 by linarith)).eventually_gt_atTop (850*Real.exp 1+8)
  filter_upwards [hU,hV,hW,eventually_ge_atTop (1:ℝ)] with
    x hUx hVx hWx hx D S P δ J hD hS0 hS hP0 hP hδ0 hδ hJ0 hJ
  let d := δ+J/D
  let r := x^(-a/4)
  let Q := P*Real.exp (P*S*(2*J/D))
  have hx0 : 0 < x := by linarith
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hx0 a).trans_le hD
  have hinv : D⁻¹ ≤ x^(-a) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hD
  have hJsmall : J/D ≤ x^(-3*a/4) := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul hJ hinv (inv_nonneg.mpr hD0.le) (Real.rpow_nonneg hx0.le _)
    rwa [← Real.rpow_add hx0,show a/4 + -a = -3*a/4 by ring] at h
  have hSdiv : S/D ≤ x^(-a/2) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul hS hinv (inv_nonneg.mpr hD0.le) (Real.rpow_nonneg hx0.le _)).trans ?_
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd : d ≤ 2*x^(-a/2) := by
    have hl := hδ.trans (Real.rpow_le_rpow_of_exponent_le hx (show -a ≤ -a/2 by linarith))
    have hr := hJsmall.trans (Real.rpow_le_rpow_of_exponent_le hx (show -3*a/4 ≤ -a/2 by linarith))
    unfold d
    linarith only [hl,hr]
  have hdHalf : d ≤ 1/2 := hd.trans (by
    rw [neg_div,Real.rpow_neg hx0.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hUx |>.trans_eq (by norm_num))
  have hPS : P*S ≤ x^(a/8) := by
    have h := mul_le_mul hP hS hS0 (Real.rpow_nonneg hx0.le _)
    rwa [← Real.rpow_add hx0,show a/16+a/16=a/8 by ring] at h
  have hEx : P*S*(2*J/D) ≤ 1 := by
    have hj : 2*J/D ≤ 2*x^(-3*a/4) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hJsmall (by norm_num)
    refine (mul_le_mul hPS hj (by positivity) (by positivity)).trans ?_
    rw [show x^(a/8)*(2*x^(-3*a/4))=2*(x^(a/8)*x^(-3*a/4)) by ring,
      ← Real.rpow_add hx0,show a/8+-3*a/4= -(5*a/8) by ring,
      Real.rpow_neg hx0.le,← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hx0 _)).mpr hVx
  have hQ0 : 0 ≤ Q := by unfold Q; positivity
  have hQ : Q ≤ Real.exp 1*x^(a/16) := by
    unfold Q
    exact (mul_le_mul hP (Real.exp_le_exp.mpr hEx) (Real.exp_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hrSq : r^2 = x^(-a/2) := by
    unfold r
    rw [← Real.rpow_two,← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hf : d+2*(3*(8*S/D)+400*r^2) ≤ 850*x^(-a/2) := by
    calc
      _ = d+48*(S/D)+800*r^2 := by ring
      _ ≤ _ := by linarith only [hd,hSdiv,hrSq]
  have hNon : 0 ≤ d+2*(3*(8*S/D)+400*r^2) := by positivity
  refine ⟨hd0,hdHalf,hQ0,hQ,?_⟩
  have hQS : Q*S ≤ Real.exp 1*x^(a/8) := by
    have h := mul_le_mul hQ hS hS0 (show 0 ≤ Real.exp 1*x^(a/16) by positivity)
    rw [show (Real.exp 1*x^(a/16))*x^(a/16) = Real.exp 1*(x^(a/16)*x^(a/16)) by ring,
      ← Real.rpow_add hx0,show a/16+a/16=a/8 by ring] at h
    exact h
  calc
    _ ≤ Real.exp 1*x^(a/8)*(850*x^(-a/2))+8*x^(-3*a/8) := by
      apply add_le_add (mul_le_mul hQS hf hNon (by positivity))
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hSdiv.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith))) (by norm_num)
    _ = (850*Real.exp 1+8)*x^(-3*a/8) := by
      rw [show Real.exp 1*x^(a/8)*(850*x^(-a/2)) =
        (850*Real.exp 1)*(x^(a/8)*x^(-a/2)) by ring,
        ← Real.rpow_add hx0, show a/8 + -a/2 = -3*a/8 by ring]
      ring
    _ < _ := by
      have hh := mul_lt_mul_of_pos_right hWx (Real.rpow_pos_of_pos hx0 (-3*a/8))
      rw [← Real.rpow_add hx0,show a/8 + -3*a/8 = -a/4 by ring] at hh
      exact hh

end JSP960.BookPrivateCavity

