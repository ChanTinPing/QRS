module

public import CriticalQueryTrueResidualForestKernelPower
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- The pointwise conversion cost pays row leverage once, including the
stationary subtraction. It stays O(N/D) in squared units for the sparse host. -/
theorem forest_centered_row_leverage (H : Finset X) (w p : X→ℝ) (B : ℝ)
    (hw : ∀ y ∈ H, 0 < w y) (hw1 : ∑ y ∈ H,w y = 1)
    (hp : ∀ y ∈ H, 0 ≤ p y) (hp1 : ∑ y ∈ H,p y = 1)
    (hmax : ∀ y ∈ H, p y / w y ≤ B) :
    (∑ y ∈ H,(p y-w y)^2/w y) ≤ B-1 := by
  have he : (∑ y ∈ H,(p y-w y)^2/w y) = (∑ y ∈ H,p y^2/w y)-1 := by
    have hs : (∑ y ∈ H,(p y-w y)^2/w y) =
        (∑ y ∈ H,p y^2/w y) - 2*(∑ y ∈ H,p y) + (∑ y ∈ H,w y) := by
      rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl (fun y hy=>by field_simp [(hw y hy).ne']; ring)
    rw [hs,hw1,hp1]
    ring
  rw [he]
  apply sub_le_sub_right
  calc
    _ ≤ ∑ y ∈ H,p y*B := by
      apply sum_le_sum
      intro y hy
      rw [pow_two,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hmax y hy) (hp y hy)
    _ = _ := by rw [←sum_mul,hp1,one_mul]

end
end JSP960.CriticalQuery.FixedSample
