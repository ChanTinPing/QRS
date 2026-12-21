module

public import SATMidBranch
@[expose] public section

/-! Swapping the two prior arms is the adjoint of the aligned branch.
The opposite branch is already symmetric. -/

noncomputable section
namespace Response.SATSign.Middle
open scoped RealInnerProductSpace

def mirror (e : Bool) (q : Place) := if e then q.swap else q

private def joint (e : Bool) (q : Place) (p s : Param) :=
  divisor q p * (1-(move e q p).val*s.val)

private theorem joint_swap (e : Bool) (q : Place) (p s : Param) :
    joint e q p s = joint e (mirror e q) s p := by
  have he (u : Place) (x y : Param) : joint e u x y = divisor u x - numerator e u x * y.val := by
    unfold joint
    rw [mul_sub,mul_one,← mul_assoc]
    change _ - divisor u x * (numerator e u x / divisor u x) * _ = _
    rw [mul_div_cancel₀ _ (divisor_pos u x).ne']
  rw [he,he]
  cases e <;> simp only [mirror,divisor,numerator,linearNum,baseNum,ite_true,
    Bool.false_eq_true,ite_false,Prod.fst_swap,Prod.snd_swap] <;> ring

theorem turned_inner (e : Bool) (q r s : Place) :
    ⟪turned e q r,atom s⟫ = ⟪atom r,turned e (mirror e q) s⟫ := by
  have h (u x y : Place) : ⟪turned e u x,atom y⟫ =
      scaleNum e u ^ 2 * 2 / (joint e u x.2 y.2 ^ 3 * joint e u x.1 y.1) := by
    rw [turned,real_inner_smul_left,atom_inner,amount,div_mul_div_comm]
    simp only [shifted,joint,mul_pow]
    ring
  have he : scaleNum e q = scaleNum e (mirror e q) := by
    cases e <;> simp [scaleNum,mirror,mul_comm]
  rw [real_inner_comm _ (atom r),h,h,he,joint_swap e q,joint_swap e q]

end Response.SATSign.Middle
