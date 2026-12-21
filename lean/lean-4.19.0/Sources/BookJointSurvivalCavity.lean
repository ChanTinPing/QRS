module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic
@[expose] public section

/-!
Explicit deterministic remainder estimates for the disabled private cavity
equation after extracting its normalized linear incidence part.
-/

namespace JSP960.BookJointSurvival

noncomputable def cavityFaceWeight (x y a b c : ℝ) : ℝ :=
  Real.exp (x+y) / ((1-a)*(1-b)*(1-c))

noncomputable def cavityChildWeight (x y a b : ℝ) : ℝ :=
  Real.exp (x+y) / ((1-a)*(1-b))

private theorem abs_mul_le_mul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_sum_two {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |x+y| ≤ 2*R := (abs_add_le _ _).trans (by linarith)

/-- The finite-dimensional second-order remainder in the z equation.
Constants are deliberately crude, uniform in the host and root. -/
theorem cavityFace_linear_error {r x y a b c : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/4)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) :
    |cavityFaceWeight x y a b c - (1+x+y+a+b+c)| ≤ 400*r^2 := by
  let X := x+y
  let S := a+b+c
  let T := a*b+a*c+b*c
  let U := a*b*c
  let D := (1-a)*(1-b)*(1-c)
  have hX : |X| ≤ 2*r := abs_sum_two hx hy
  have hS : |S| ≤ 3*r := (abs_add_le _ _).trans (by
    linarith [abs_add_le a b])
  have hT : |T| ≤ 3*r^2 := (abs_add_le _ _).trans (by
    linarith [abs_add_le (a*b) (a*c),abs_mul_le_mul ha hb,abs_mul_le_mul ha hc,
      abs_mul_le_mul hb hc])
  have hU : |U| ≤ r^2 := by
    have h := abs_mul_le_mul (abs_mul_le_mul ha hb) hc
    dsimp [U]
    refine h.trans ?_
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r by linarith)]
  have hTU : |T-U| ≤ 4*r^2 := (abs_sub _ _).trans (by linarith)
  have hXD : |X+S| ≤ 5*r := (abs_add_le _ _).trans (by linarith)
  have hOne : |1+X+S| ≤ 3 := (abs_add_le _ _).trans (by linarith [abs_add_le 1 X,abs_one (α := ℝ)])
  have hTa : (1/2 : ℝ) ≤ 1-a := by linarith [le_abs_self a]
  have hTb : (1/2 : ℝ) ≤ 1-b := by linarith [le_abs_self b]
  have hTc : (1/2 : ℝ) ≤ 1-c := by linarith [le_abs_self c]
  have hD : (1/8 : ℝ) ≤ D := by
    dsimp [D]
    have hAB := mul_le_mul hTa hTb (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith)
    exact (show (1/8 : ℝ) = (1/2* (1/2))*(1/2) by norm_num).le.trans
      (mul_le_mul hAB hTc (by norm_num) (by positivity))
  have hD0 : 0 < D := by linarith
  have hE : |Real.exp X - 1 - X| ≤ 4*r^2 := by
    have hR : |X| ≤ 1 := by linarith
    refine (Real.abs_exp_sub_one_sub_id_le hR).trans ?_
    rw [← sq_abs]
    nlinarith [mul_nonneg (show 0 ≤ 2*r-|X| by linarith)
      (show 0 ≤ 2*r+|X| by positivity)]
  have hPoly : 1+X-D*(1+X+S) = S*(X+S) - (T-U)*(1+X+S) := by
    dsimp [X,S,T,U,D]
    ring
  have hB : |1+X-D*(1+X+S)| ≤ 27*r^2 := by
    rw [hPoly]
    refine (abs_sub _ _).trans ?_
    linarith [abs_mul_le_mul hS hXD,abs_mul_le_mul hTU hOne]
  have hNum : |Real.exp X - D*(1+X+S)| ≤ 31*r^2 := by
    rw [show Real.exp X - D*(1+X+S) =
        (Real.exp X - 1 - X)+(1+X-D*(1+X+S)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hEq : cavityFaceWeight x y a b c - (1+x+y+a+b+c) =
      (Real.exp X - D*(1+X+S))/D := by
    unfold cavityFaceWeight
    change Real.exp X / D - (1+x+y+a+b+c) = _
    field_simp [ne_of_gt hD0]
    dsimp [S,X]
    ring
  rw [hEq,abs_div,abs_of_pos hD0]
  apply (div_le_iff₀ hD0).2
  calc
    _ ≤ 31*r^2 := hNum
    _ ≤ 400*r^2*(1/8) := by nlinarith [sq_nonneg r]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The normalized directed incidence equation, once in the small
ball, has bounded forcing of order 1/h uniformly. -/
theorem cavityChild_weight_bounded {r x y a b : ℝ} (hr : r ≤ 1/4)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    0 ≤ cavityChildWeight x y a b ∧ cavityChildWeight x y a b ≤ 8 := by
  have hX : |x+y| ≤ 1/2 := (abs_sum_two hx hy).trans (by linarith)
  have hTa : (1/2 : ℝ) ≤ 1-a := by linarith [le_abs_self a]
  have hTb : (1/2 : ℝ) ≤ 1-b := by linarith [le_abs_self b]
  have hD : (1/4 : ℝ) ≤ (1-a)*(1-b) := by
    have hh := mul_le_mul hTa hTb (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith)
    norm_num at hh ⊢
    exact hh
  have hD0 : 0 < (1-a)*(1-b) := by linarith
  have hSq : (x+y)^2 ≤ 1/4 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (show 0 ≤ 1/2-|x+y| by linarith)
      (show 0 ≤ 1/2+|x+y| by positivity)]
  have hR := Real.abs_exp_sub_one_sub_id_le (hX.trans (by norm_num : (1/2 : ℝ) ≤ 1))
  have hE : Real.exp (x+y) ≤ 2 := by
    linarith [le_abs_self (x+y),le_abs_self (Real.exp (x+y)-1-(x+y))]
  unfold cavityChildWeight
  exact ⟨div_nonneg (Real.exp_pos _).le hD0.le,(div_le_iff₀ hD0).2 (by linarith)⟩

end JSP960.BookJointSurvival

