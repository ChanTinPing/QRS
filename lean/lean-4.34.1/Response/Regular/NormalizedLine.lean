module

public import Response.Regular.TensorLines
public import Response.Regular.RowCosts
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B : Type*} [Fintype B]

theorem row_size_estimate {k D e ε : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ D)
    (he : 0 ≤ e) (em : e ≤ 3) (ep : ε ≤ 1) :
    let z := reciprocalRoot k
    let V := √(k*D+e)
    √D ≤ z*V ∧ √e ≤ V ∧
      3*√2*√e + 2*ε*e + 4*k*√D ≤ 14*k*z*V ∧
      3*√(4/k)*√e ≤ 6*z*V := by
  intro z V
  have kp : 0 < k := by linarith
  obtain ⟨zp,zl,zk⟩ := root_scale hk
  have g : √D ≤ z*V := by
    refine (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg zp.le (sqrt_nonneg _))).mp ?_
    rw [sq_sqrt hd,mul_pow,sq_sqrt (by positivity),mul_add,← mul_assoc,zk,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have h : √e ≤ V := sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  refine ⟨g,h,?_,?_⟩
  · have z1 : 1 ≤ k*z := by
      have b := mul_le_mul_of_nonneg_left zl (mul_nonneg kp.le zp.le)
      change z^2*k = 1 at zk
      change k*z*z ≤ k*z*1 at b
      linarith
    have v := h.trans (le_mul_of_one_le_left (sqrt_nonneg _) z1)
    have l : √2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
    have m : e ≤ 2*√e := by nlinarith [sq_sqrt he,sqrt_nonneg e]
    linarith only [mul_le_mul_of_nonneg_right l (sqrt_nonneg e),m,
      mul_le_mul_of_nonneg_right ep he,v,mul_le_mul_of_nonneg_left g kp.le]
  · have u : √(4/k) = 2*z := by
      unfold z reciprocalRoot
      rw [sqrt_div (by norm_num),show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
      ring
    rw [u]
    linarith only [mul_le_mul_of_nonneg_left h zp.le]

theorem normalized_line {k D e ε : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ D)
    (he : 0 ≤ e) (em : e ≤ 3) (ep : ε ≤ 1) (m y P v : B → ℝ)
    (np : ∀ b, 0 ≤ P b) (norm : ∑ b, P b = 1) (floor : 1/16 ≤ ∑ b, m b)
    (h : ∀ b, v b = m b/(∑ j, m j) - P b)
    (corr : ∀ S : Finset B, (∑ b ∈ S, |m b-y b|) ≤ 3*√(∑ b ∈ S, y b)*√e + 2*ε*e)
    (mass : ∑ b, y b ≤ 2) (tv : ∑ b, |y b-P b| ≤ 4*k*√D) :
    let z := reciprocalRoot k
    let V := √(k*D+e)
    (∑ b, |v b|) ≤ 448*k*z*V ∧
    ∀ S : Finset B, (∑ b ∈ S, y b) ≤ 4/k → (∑ b ∈ S, P b) ≤ 4/k →
      |∑ b ∈ S, (y b-P b)| ≤ 4*√D →
      |∑ b ∈ S, v b| ≤ 1056*z*V + 32*ε*e := by
  intro z V
  have kp : 0 < k := by linarith
  obtain ⟨f,_,g,j⟩ := row_size_estimate hk hd he em ep
  obtain ⟨a,b⟩ := shifted_variation m y P v np norm floor h
  have r : (∑ b, |m b-y b|) + (∑ b, |y b-P b|) ≤ 14*k*z*V := by
    have u := mul_le_mul_of_nonneg_right (sqrt_le_sqrt mass) (sqrt_nonneg e)
    linarith only [u,corr Finset.univ,tv,g]
  constructor
  · linarith only [b,r]
  intro S q p u
  have l := mul_le_mul p (a.trans r) (abs_nonneg _) (by positivity)
  rw [show 4/k*(14*k*z*V) = 56*z*V by field_simp; ring] at l
  have w := mul_le_mul_of_nonneg_right (sqrt_le_sqrt q) (sqrt_nonneg e)
  linarith only [w,corr S,l,u,j,f,shifted_restriction S m y P v np floor h]

end Response.Regular
