module

public import CriticalQueryTrueResidualForestTiltedOperator
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestTiltedConditional (H : Finset X) (P : X→X→ℝ) (C v : X→ℝ) (x : X) :=
  forestKernelApply H P (fun y=>C y*v y) x / forestKernelApply H P C x

theorem forest_kernel_tilt_floor (H : Finset X) (P : X→X→ℝ) (C : X→ℝ)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hP1 : ∀ x∈H,∑ y∈H,P x y=1)
    (hC : ∀ x∈H,1/2≤C x) (x : X) (hx : x∈H) :
    1/2≤forestKernelApply H P C x := by
  have hL : (∑ y ∈ H,P x y*(1/2:ℝ))≤∑ y ∈ H,P x y*C y :=
    sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hC y hy) (hP x hx y hy))
  rw [←sum_mul,hP1 x hx,one_mul] at hL
  exact hL

theorem forest_tilt_pair_conditional_exact (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (A C u v : X→ℝ)
    (hZ : forestWeightedPair H w P A C≠0) (hPC : ∀ x∈H,forestKernelApply H P C x≠0) :
    forestWeightedPair H w P (fun x=>A x*u x) (fun x=>C x*v x) =
      forestWeightedPair H w P A C * forestExpect H (forestTiltedMarginal H w P A C)
        (fun x=>u x*forestTiltedConditional H P C v x) := by
  let Z := forestWeightedPair H w P A C
  change _ = Z * ∑ x ∈ H,
    (w x*A x*forestKernelApply H P C x/Z)*(u x*forestTiltedConditional H P C v x)
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  change w x*((A x*u x)*forestKernelApply H P (fun y=>C y*v y) x)=_
  unfold forestTiltedConditional
  let a := forestKernelApply H P C x
  let b := forestKernelApply H P (fun y=>C y*v y) x
  change w x*(A x*u x*b)=Z*(w x*A x*a/Z*(u x*(b/a)))
  field_simp [show a≠0 from hPC x hx,show Z≠0 from hZ]
  ring

/-- The conditional step in the true tilted two-point law contracts
centered scores from the recipient marginal to the source marginal. -/
theorem forest_tilted_conditional_contract (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C v : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1)
    (hw : ∀ x∈H,0≤w x) (hw1 : ∑ x∈H,w x=1)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hP1 : ∀ x∈H,∑ y∈H,P x y=1)
    (hDB : ∀ x∈H,∀ y∈H,w x*P x y=w y*P y x)
    (hA : ∀ x∈H,1/2≤A x ∧ A x≤2) (hC : ∀ x∈H,1/2≤C x ∧ C x≤2)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g)
    (hNu : forestExpect H (forestTiltedMarginal H w P C A) v=0) :
    let u := forestTiltedConditional H P C v
    let μ := forestTiltedMarginal H w P A C
    let ν := forestTiltedMarginal H w P C A
    forestExpect H μ u=0 ∧ forestL2 H μ u ≤ 4352*ω*forestL2 H ν v := by
  let u := forestTiltedConditional H P C v
  let μ := forestTiltedMarginal H w P A C
  let ν := forestTiltedMarginal H w P C A
  let Z := forestWeightedPair H w P A C
  let Z' := forestWeightedPair H w P C A
  have hPC : ∀ x∈H,0<forestKernelApply H P C x := by
    intro x hx
    exact (by norm_num : (0:ℝ)<1/2).trans_le
      (forest_kernel_tilt_floor H P C hP hP1 (fun y hy=>(hC y hy).1) x hx)
  have hZ0 := (forest_tilt_construct_means H w P A C hw hw1 hP hP1 hA hC).1.1
  have hZ : 0<Z := by linarith only [hZ0]
  have hZ' : Z=Z' := forest_weighted_pair_reversal H w P hDB A C
  have hMu : forestExpect H μ u=0 := by
    have he := forest_tilt_pair_conditional_exact H w P A C (fun _=>1) v hZ.ne' (fun x hx=>(hPC x hx).ne')
    simp only [mul_one,one_mul] at he
    change forestWeightedPair H w P A (fun x=>C x*v x)=Z*forestExpect H μ u at he
    rw [forest_weighted_pair_reversal H w P hDB] at he
    rw [forest_tilt_pair_marginal_exact H w P C A v (hZ'.symm.trans_ne hZ.ne'),hNu,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hZ.ne'
  have hm0 : ∀ x∈H,0≤μ x := by
    intro x hx
    change 0≤w x*A x*forestKernelApply H P C x/Z
    exact div_nonneg (mul_nonneg (mul_nonneg (hw x hx) (by linarith only [(hA x hx).1])) (hPC x hx).le) hZ.le
  refine ⟨hMu,?_⟩
  have hCov := forest_tilted_covariance_bound H w P A C u v ω hω hω1 hw hw1 hP hP1 hA hC hOp hMu hNu
  rw [forest_tilt_pair_conditional_exact H w P A C u v hZ.ne' (fun x hx=>(hPC x hx).ne'),
    mul_div_cancel_left₀ _ hZ.ne'] at hCov
  have hL0 : 0≤forestL2 H μ u := Real.sqrt_nonneg _
  have hR0 : 0≤forestL2 H ν v := Real.sqrt_nonneg _
  have he : forestExpect H μ (fun x=>u x*u x)=(forestL2 H μ u)^2 := by
    unfold forestL2
    rw [Real.sq_sqrt]
    · simp only [pow_two]
    · exact sum_nonneg (fun x hx=>mul_nonneg (hm0 x hx) (sq_nonneg _))
  change |forestExpect H μ (fun x=>u x*u x)|≤4352*ω*forestL2 H μ u*forestL2 H ν v at hCov
  rw [he,abs_of_nonneg (sq_nonneg _)] at hCov
  change forestL2 H μ u≤4352*ω*forestL2 H ν v
  by_cases h : forestL2 H μ u=0
  · rw [h]; positivity
  · apply (mul_le_mul_right (lt_of_le_of_ne hL0 (Ne.symm h))).mp
    nlinarith only [hCov]

end
end JSP960.CriticalQuery.FixedSample
