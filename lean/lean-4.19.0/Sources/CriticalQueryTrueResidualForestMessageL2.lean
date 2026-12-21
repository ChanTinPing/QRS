module

public import CriticalQueryTrueResidualForestBranchL2Product
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_l2_congr_host (H : Finset X) (w f g : X→ℝ)
    (he : ∀ x ∈ H,f x=g x) :
    forestL2 H w f = forestL2 H w g := by
  unfold forestL2 forestExpect
  congr 1
  exact sum_congr rfl (fun x hx=>by change w x*f x^2=w x*g x^2; rw [he x hx])

theorem forest_l2_mul_pos (H : Finset X) (w f : X→ℝ) (a : ℝ) (ha : 0≤a) :
    forestL2 H w (fun x=>a*f x)=a*forestL2 H w f := by
  unfold forestL2 forestExpect
  have he : (∑ x ∈ H,w x*(a*f x)^2) = a^2*(∑ x ∈ H,w x*(f x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun x hx=>by ring)
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

theorem forest_message_l2 (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (psi : X→ℝ) (δ : ℝ)
    (hw1 : ∑ y ∈ H,w y=1) (hp : ∀ x ∈ H,∑ y ∈ H,P x y=1)
    (hz : 1/2≤forestExpect H w psi)
    (hL : ∀ f : X→ℝ, forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) f) ≤
      δ*forestL2 H w f) :
    forestL2 H w (forestMessage H w P psi) ≤ 2*δ*forestL2 H w (fun y=>psi y-1) := by
  let z := forestExpect H w psi
  let Q := fun x y=>P x y-w y
  let f := fun y=>psi y-1
  have hz0 : 0<z := by change 1/2≤z at hz; linarith
  have hEq : ∀ x ∈ H,forestMessage H w P psi x = (1/z)*forestKernelApply H Q f x := by
    intro x hx
    rw [forest_message_centered_kernel H w P psi x hz0.ne']
    have he : (∑ y ∈ H,Q x y)=0 := by unfold Q; rw [sum_sub_distrib,hp x hx,hw1,sub_self]
    simp only [forestKernelApply,f,mul_sub,mul_one,sum_sub_distrib,he,sub_zero]
    change _ / z = 1/z * _
    ring
  rw [forest_l2_congr_host H w _ _ hEq,forest_l2_mul_pos H w _ _ (by positivity)]
  have htwo : 1/z≤2 := (div_le_iff₀ hz0).2 (by linarith)
  refine (mul_le_mul_of_nonneg_left (hL f) (by positivity : 0≤1/z)).trans ?_
  have hpos : 0≤δ*forestL2 H w f := (Real.sqrt_nonneg _).trans (hL f)
  calc
    _ ≤ 2*(δ*forestL2 H w f) := mul_le_mul_of_nonneg_right htwo hpos
    _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample
