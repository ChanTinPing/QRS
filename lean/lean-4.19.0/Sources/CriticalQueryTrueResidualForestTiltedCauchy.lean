module

public import CriticalQueryTrueResidualForestWholeRatio
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_expect_cauchy (H : Finset X) (w f g : X→ℝ)
    (hw : ∀ x ∈ H,0≤w x) :
    |forestExpect H w (fun x=>f x*g x)|≤forestL2 H w f*forestL2 H w g := by
  let a := fun x=>Real.sqrt (w x)*|f x|
  let b := fun x=>Real.sqrt (w x)*|g x|
  have ha : (∑ x ∈ H,(a x)^2)=forestExpect H w (fun x=>f x^2) := by
    exact sum_congr rfl (fun x hx=>by simp [a,mul_pow,sq_abs,Real.sq_sqrt (hw x hx)])
  have hb : (∑ x ∈ H,(b x)^2)=forestExpect H w (fun x=>g x^2) := by
    exact sum_congr rfl (fun x hx=>by simp [b,mul_pow,sq_abs,Real.sq_sqrt (hw x hx)])
  calc
    _ ≤ ∑ x ∈ H,|w x*(f x*g x)| := abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ H,a x*b x := by
      apply sum_congr rfl
      intro x hx
      rw [abs_mul,abs_mul,abs_of_nonneg (hw x hx)]
      calc
        _ = (Real.sqrt (w x)*Real.sqrt (w x))*(|f x| * |g x|) := by
          rw [←pow_two,Real.sq_sqrt (hw x hx)]
        _ = _ := by unfold a b; ring
    _ ≤ _ := by unfold forestL2; rw [←ha,←hb]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem forest_l2_weight_domination (H : Finset X) (w v f : X→ℝ) (C : ℝ) (hC : 0≤C)
    (h : ∀ x∈H,w x≤C*v x) :
    forestL2 H w f≤Real.sqrt C*forestL2 H v f := by
  unfold forestL2 forestExpect
  rw [←Real.sqrt_mul hC,mul_sum]
  exact Real.sqrt_le_sqrt (sum_le_sum (fun x hx=>by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)))

theorem forest_l2_mul_bounded (H : Finset X) (w a f : X→ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ x∈H,0≤w x) (ha : ∀ x∈H,|a x|≤C) :
    forestL2 H w (fun x=>a x*f x)≤C*forestL2 H w f := by
  unfold forestL2 forestExpect
  rw [←Real.sqrt_sq hC,←Real.sqrt_mul (sq_nonneg C),mul_sum]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x hx
  change w x*(a x*f x)^2≤C^2*(w x*f x^2)
  rw [mul_pow]
  have hp : (a x)^2≤C^2 := by
    rw [←sq_abs (a x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha x hx) 2
  calc
    _ = (a x)^2*(w x*f x^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (mul_nonneg (hw x hx) (sq_nonneg _))

end
end JSP960.CriticalQuery.FixedSample
