module

public import CriticalQueryTrueResidualForestBranchStationary
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*} [DecidableEq I]

def forestL2 (H : Finset X) (w f : X→ℝ) : ℝ :=
  Real.sqrt (forestExpect H w (fun x=>(f x)^2))

omit [DecidableEq I] in
theorem forest_l2_of_point_sum (H : Finset X) (w f : X→ℝ) (s : Finset I) (u : I→X→ℝ)
    (C : ℝ) (hC : 0≤C) (hw : ∀ x ∈ H,0≤w x)
    (hf : ∀ x ∈ H, |f x|≤C*(∑ i ∈ s,|u i x|)) :
    forestL2 H w f ≤ C * ∑ i ∈ s,forestL2 H w (u i) := by
  let a := fun i x=>Real.sqrt (w x)*|u i x|
  have ha : ∀ i, (∑ x ∈ H,(a i x)^2) = ∑ x ∈ H,w x*(u i x)^2 := by
    intro i
    exact sum_congr rfl (fun x hx=>by simp [a,mul_pow,Real.sq_sqrt (hw x hx),sq_abs])
  have hL : (∑ x ∈ H,w x*(∑ i ∈ s,|u i x|)^2) = ∑ x ∈ H,(∑ i ∈ s,a i x)^2 := by
    exact sum_congr rfl (fun x hx=>by simp [a,←mul_sum,mul_pow,Real.sq_sqrt (hw x hx)])
  have hCS : (∑ x ∈ H,w x*(∑ i ∈ s,|u i x|)^2) ≤
      (∑ i ∈ s,forestL2 H w (u i))^2 := by
    rw [hL]
    simp only [forestL2,forestExpect,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simpa only [ha,←pow_two] using Real.sum_mul_le_sqrt_mul_sqrt H (a j) (a i)
  have hz : 0≤C * ∑ i ∈ s,forestL2 H w (u i) :=
    mul_nonneg hC (sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨hz,?_⟩
  calc
    forestExpect H w (fun x=>f x^2) ≤ ∑ x ∈ H,w x*(C*(∑ i ∈ s,|u i x|))^2 := by
      apply sum_le_sum
      intro x hx
      refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
      change f x^2 ≤ _
      rw [←sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
    _ = C^2*(∑ x ∈ H,w x*(∑ i ∈ s,|u i x|)^2) := by
      rw [mul_sum]
      exact sum_congr rfl (fun x hx=>by ring)
    _ ≤ (C * ∑ i ∈ s,forestL2 H w (u i))^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)

theorem forest_product_l2 (H : Finset X) (w : X→ℝ) (s : Finset I) (u : I→X→ℝ)
    (T : ℝ) (hT : 0≤T) (hw : ∀ x ∈ H,0≤w x)
    (hsize : ∀ x ∈ H,∑ i ∈ s,|u i x|≤T) :
    forestL2 H w (fun x=>(∏ i ∈ s,(1+u i x))-1) ≤
      (1+Real.exp T*T)*∑ i ∈ s,forestL2 H w (u i) := by
  apply forest_l2_of_point_sum H w _ s u (1+Real.exp T*T) (by positivity) hw
  intro x hx
  let C := ∑ i ∈ s,|u i x|
  have hC : 0≤C := sum_nonneg (fun _ _=>abs_nonneg _)
  let L := ∑ i ∈ s,u i x
  let p := ∏ i ∈ s,(1+u i x)
  have htail : |p-1-L|≤Real.exp T*T*C := by
    refine (forest_product_taylor_abs s (fun i=>u i x)).trans ?_
    calc
      _ ≤ Real.exp T * (T*C) := mul_le_mul (Real.exp_le_exp.mpr (hsize x hx))
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hsize x hx) hC)
        (sq_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  change |p-1|≤_
  calc
    _ = |L+(p-1-L)| := by congr 1; ring
    _ ≤ |L|+|p-1-L| := abs_add_le _ _
    _ ≤ C+Real.exp T*T*C := add_le_add (abs_sum_le_sum_abs _ _) htail
    _ = _ := by unfold C; ring

end
end JSP960.CriticalQuery.FixedSample
