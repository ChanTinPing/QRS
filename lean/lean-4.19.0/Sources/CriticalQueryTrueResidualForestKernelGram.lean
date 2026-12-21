module

public import CriticalQueryTrueResidualForestDegreeNorm
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- The stationary Gram of the centered one-step kernel is exactly the
centered two-step kernel, retained with its signed entries. -/
theorem forest_centered_kernel_gram (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (hw : ∑ x ∈ H, w x = 1)
    (hdb : ∀ x ∈ H, ∀ y ∈ H, w x * P x y = w y * P y x)
    (hrow : ∀ y ∈ H, ∑ x ∈ H, P y x = 1)
    (y z : X) (hy : y ∈ H) (hz : z ∈ H) :
    (∑ x ∈ H, w x * (P x y-w y) * (P x z-w z)) =
      w y * ((∑ x ∈ H, P y x * P x z)-w z) := by
  have hstat : ∀ y ∈ H, ∑ x ∈ H, w x * P x y = w y := by
    intro a ha
    calc
      _ = ∑ x ∈ H, w a * P a x := sum_congr rfl (fun x hx=>hdb x hx a ha)
      _ = _ := by rw [←mul_sum,hrow a ha,mul_one]
  have hsplit : (∑ x ∈ H, w x * (P x y-w y)*(P x z-w z)) =
      (∑ x ∈ H, (w x * P x y)*P x z) -
        (∑ x ∈ H, w x * P x y)*w z -
        (∑ x ∈ H, w x * P x z)*w y +
        (∑ x ∈ H, w x)* (w y*w z) := by
    simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    ring
  rw [hsplit,hstat y hy,hstat z hz,hw,one_mul,mul_sub]
  have he : (∑ x ∈ H, w x * P x y * P x z) =
      w y*(∑ x ∈ H, P y x * P x z) := by
    rw [mul_sum]
    exact sum_congr rfl (fun x hx=>by rw [hdb x hx y hy]; ring)
  rw [he]
  ring

end
end JSP960.CriticalQuery.FixedSample
