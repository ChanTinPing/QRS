module

public import CriticalQueryTrueResidualForestMessageRecurrence
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_kernel_iterate_add (H : Finset X) (Q : X→X→ℝ) (f g : X→ℝ) (k : ℕ) (x : X) :
    forestKernelIterate H Q (fun y=>f y+g y) k x =
      forestKernelIterate H Q f k x+forestKernelIterate H Q g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [forestKernelIterate,forestKernelApply,ih,mul_add,sum_add_distrib]

theorem forest_kernel_iterate_step (H : Finset X) (Q : X→X→ℝ) (f : X→ℝ) (k : ℕ) (x : X) :
    forestKernelIterate H Q (forestKernelApply H Q f) k x =
      forestKernelIterate H Q f (k+1) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [forestKernelIterate, forestKernelApply, ih]

/-- Layer sums of branch messages expand exactly in matrix powers up to a
finite depth, retaining the nonlinear defects at the layer they arise. -/
theorem forest_message_depth_expansion (H : Finset X) (Q : X→X→ℝ)
    (g e : ℕ → X→ℝ)
    (hrec : ∀ k x,g k x = e k x + forestKernelApply H Q (g (k+1)) x)
    (k : ℕ) (x : X) :
    g 0 x = (∑ j ∈ range k,forestKernelIterate H Q (e j) j x) +
      forestKernelIterate H Q (g k) k x := by
  induction k with
  | zero => simp [forestKernelIterate]
  | succ k ih =>
    have he : g k = fun y=>e k y+forestKernelApply H Q (g (k+1)) y := funext (hrec k)
    calc
      _ = (∑ j ∈ range k,forestKernelIterate H Q (e j) j x) +
          forestKernelIterate H Q (g k) k x := ih
      _ = _ := by
        rw [he,forest_kernel_iterate_add,forest_kernel_iterate_step,sum_range_succ]
        ring

end
end JSP960.CriticalQuery.FixedSample
