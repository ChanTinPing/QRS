module

public import CriticalQueryTrueResidualForestTiltedMarginals
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_weighted_pair_reversal (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (hDB : ∀ x∈H,∀ y∈H,w x*P x y=w y*P y x) (f g : X→ℝ) :
    forestWeightedPair H w P f g=forestWeightedPair H w P g f := by
  simp only [forestWeightedPair,forestExpect,forestKernelApply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  calc
    _ = (w y*P y x)*f y*g x := by ring
    _ = _ := by rw [hDB y hy x hx]; ring

theorem forest_l2_const_upper (H : Finset X) (w f : X→ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ x∈H,0≤w x) (hw1 : ∑ x∈H,w x=1)
    (hf : ∀ x∈H,|f x|≤C) : forestL2 H w f≤C := by
  change Real.sqrt (∑ x ∈ H,w x*f x^2)≤_
  rw [←Real.sqrt_sq hC]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ x ∈ H,w x*C^2 := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left ?_ (hw x hx)
      rw [←sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
    _ = _ := by rw [←sum_mul,hw1,one_mul]

/-- Normalized edge-residue covariance under the true separately tilted
endpoint marginals. The order is the signed spectral order ω, not the
total-variation row discrepancy. -/
theorem forest_tilted_covariance_bound (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C u v : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1)
    (hw : ∀ x∈H,0≤w x) (hw1 : ∑ x ∈ H,w x=1)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hP1 : ∀ x∈H,∑ y ∈ H,P x y=1)
    (hA : ∀ x∈H,1/2≤A x ∧ A x≤2) (hC : ∀ x∈H,1/2≤C x ∧ C x≤2)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g)
    (hMu : forestExpect H (forestTiltedMarginal H w P A C) u=0)
    (hNu : forestExpect H (forestTiltedMarginal H w P C A) v=0) :
    |forestWeightedPair H w P (fun x=>A x*u x) (fun x=>C x*v x)/forestWeightedPair H w P A C|≤
      4352*ω*forestL2 H (forestTiltedMarginal H w P A C) u*
        forestL2 H (forestTiltedMarginal H w P C A) v := by
  let Z := forestWeightedPair H w P A C
  let Z' := forestWeightedPair H w P C A
  let f := fun x=>A x*u x
  let g := fun x=>C x*v x
  let L := forestL2 H (forestTiltedMarginal H w P A C) u
  let R := forestL2 H (forestTiltedMarginal H w P C A) v
  have hm := forest_tilt_construct_means H w P A C hw hw1 hP hP1 hA hC
  have hn := forest_tilt_construct_means H w P C A hw hw1 hP hP1 hC hA
  have hZ : 0<Z := by have hh := hm.1.1; change 1/4≤Z at hh; linarith
  have hZ' : 0<Z' := by have hh := hn.1.1; change 1/4≤Z' at hh; linarith
  have hF := forest_tilt_pair_marginal_exact H w P A C u hZ.ne'
  have hG := forest_tilt_pair_marginal_exact H w P C A v hZ'.ne'
  rw [hMu,mul_zero] at hF
  rw [hNu,mul_zero] at hG
  have hAM : 1/2≤forestExpect H w A := by
    have he : (∑ x ∈ H,w x*(1/2:ℝ))≤forestExpect H w A :=
      sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hA x hx).1 (hw x hx))
    rw [←sum_mul,hw1,one_mul] at he
    exact he
  have hCM : 1/2≤forestExpect H w C := by
    have he : (∑ x ∈ H,w x*(1/2:ℝ))≤forestExpect H w C :=
      sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hC x hx).1 (hw x hx))
    rw [←sum_mul,hw1,one_mul] at he
    exact he
  have hAL : forestL2 H w A≤2 := forest_l2_const_upper H w A 2 (by norm_num) hw
    (hw1) (fun x hx=>by rw [abs_of_nonneg (by linarith only [(hA x hx).1])]; exact (hA x hx).2)
  have hCL : forestL2 H w C≤2 := forest_l2_const_upper H w C 2 (by norm_num) hw
    (hw1) (fun x hx=>by rw [abs_of_nonneg (by linarith only [(hC x hx).1])]; exact (hC x hx).2)
  have hnum := forest_tilted_pair_signed H w P A C u v ω hω hω1 hw hOp hAM hCM hAL hCL hF hG
  have hLF : forestL2 H w f≤8*L := forest_tilt_endpoint_norm H w P A C u hw hA hm.2
  have hRG : forestL2 H w g≤8*R := forest_tilt_endpoint_norm H w P C A v hw hC hn.2
  have hL0 : 0≤L := Real.sqrt_nonneg _
  have hR0 : 0≤R := Real.sqrt_nonneg _
  have hfg := mul_le_mul hLF hRG (show 0≤forestL2 H w g from Real.sqrt_nonneg _) (by positivity : 0≤8*L)
  have hB : |forestWeightedPair H w P f g|≤1088*ω*L*R := by
    refine hnum.trans ?_
    calc
      _ = (17*ω)*(forestL2 H w f*forestL2 H w g) := by ring
      _ ≤ (17*ω)*(8*L*(8*R)) := mul_le_mul_of_nonneg_left hfg (by positivity)
      _ = _ := by ring
  change |forestWeightedPair H w P f g/Z|≤4352*ω*L*R
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_iff₀ hZ).2
  refine hB.trans ?_
  have hz := mul_le_mul_of_nonneg_left hm.1.1 (by positivity : 0≤4352*ω*L*R)
  nlinarith only [hz]

end
end JSP960.CriticalQuery.FixedSample
