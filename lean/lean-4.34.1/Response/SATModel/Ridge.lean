module

public import Response.SATModel.RankTwo
@[expose] public section

/-!
# Finite local price implies the uniform low-block test

The small matrix, its two columns, and a 62 by 62 positive form are
calibrated once, jointly, at one arbitrary auxiliary law. The true
arm can then vary throughout an entire spectral ball.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open ER (Law)
open scoped RealInnerProductSpace

structure Ridge.Fit (r : Ridge) (R : Law) : Prop where
  left : ColumnPrice R p31 r.D
  right : ColumnPrice R p78 r.E
  aa : assign (atom p31) r.D ≤ r.a - 0.000192
  ab : |assign (atom p31) r.E - r.b| ≤ 0.000008
  bb : assign (atom p78) r.E ≤ r.c - 0.000192
  det : 0 < r.a * r.c - r.b^2
  paid : ∀ v : Line, 0 ≤ face v r.matrix

variable {r : Ridge} {d : ℝ} {P R : Law}

theorem Ridge.Fit.low (hr : r.Fit R) (ha : Alive R)
    (hp : Alive P) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713)
    (hn : NearArm d P R) : LowBlock d P := by
  have hd' : 0 ≤ d := by linarith
  have hk := rebate_passive hp hd h₁ h₂
  have hx := (abs_le.mp (hr.left.probe hp ha hd' hn hk small31 small31)).2
  have hy := (abs_le.mp (hr.right.probe hp ha hd' hn hk small78 small78)).2
  have hz := hr.right.probe hp ha hd' hn hk small31 small78
  intro z
  let x := excess.mul z
  have hh : Narrow 62 x := narrow_excess z
  have h := refund_form hk
    ((hr.left.true_value hp ha hd' hn hh).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
    ((hr.right.true_value hp ha hd' hn hh).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
    (A := r.a) (B := r.b) (C := r.c)
    (by linarith only [hx,hr.aa])
    ((abs_sub_le _ _ _).trans ((add_le_add hz hr.ab).trans (by norm_num)))
    (by linarith only [hy,hr.bb]) hr.det
  have hcert := hr.paid (coord (excess.mul z))
  rw [Ridge.formula] at hcert
  exact h.trans (sub_nonneg.mp hcert)

#print axioms Ridge.Fit.low
end Response.SATModel.Field
