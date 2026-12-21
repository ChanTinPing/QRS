module

public import CriticalQueryTrueResidualForestHostLeverage
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I X : Type*}

/-- Exact decomposition for recursive mixing: each child enters linearly,
plus the centered degree field, quadratic product remainder and scalar
normalization error. No error is hidden inside an iterated transition. -/
theorem forest_message_recurrence (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (s : Finset I) (u : I→X→ℝ) (d : X→ℝ) (x : X)
    (hw : ∑ y ∈ H,w y = 1) (hp : ∑ y ∈ H,P x y = 1)
    (hz : forestExpect H w (fun y=>(1+d y)*∏ j ∈ s,(1+u j y)) ≠ 0) :
    let Q := fun x y=>P x y-w y
    let psi := fun y=>(1+d y)*∏ j ∈ s,(1+u j y)
    let rem := fun y=>psi y-1-d y-∑ j ∈ s,u j y
    let m := forestMessage H w P psi x
    m = forestKernelApply H Q d x + (∑ j ∈ s,forestKernelApply H Q (u j) x) +
      forestKernelApply H Q rem x + (1-forestExpect H w psi)*m := by
  dsimp only
  let Q := fun x y=>P x y-w y
  let psi := fun y=>(1+d y)*∏ j ∈ s,(1+u j y)
  let rem := fun y=>psi y-1-d y-∑ j ∈ s,u j y
  let m := forestMessage H w P psi x
  let z := forestExpect H w psi
  change m = forestKernelApply H Q d x + (∑ j ∈ s,forestKernelApply H Q (u j) x) +
    forestKernelApply H Q rem x + (1-z)*m
  have h0 : ∑ y ∈ H,Q x y = 0 := by unfold Q; rw [sum_sub_distrib,hp,hw,sub_self]
  have he : forestKernelApply H Q psi x =
      forestKernelApply H Q d x + (∑ j ∈ s,forestKernelApply H Q (u j) x) +
        forestKernelApply H Q rem x := by
    have he1 : (∑ y ∈ H,Q x y* (∑ j ∈ s,u j y)) =
        ∑ j ∈ s,forestKernelApply H Q (u j) x := by
      simp only [mul_sum,forestKernelApply]
      exact sum_comm
    have hpoint : ∀ y, Q x y*psi y = Q x y + Q x y*d y +
        Q x y*(∑ j ∈ s,u j y) + Q x y*rem y := by
      intro y
      unfold rem
      ring
    unfold forestKernelApply at *
    simp only [hpoint,sum_add_distrib,h0,zero_add,he1]
  have hm : m = forestKernelApply H Q psi x / z :=
    forest_message_centered_kernel H w P psi x hz
  rw [← he,hm]
  field_simp [show z ≠ 0 from hz]
  ring

end
end JSP960.CriticalQuery.FixedSample
