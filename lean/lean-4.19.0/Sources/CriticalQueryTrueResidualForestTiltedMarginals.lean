module

public import CriticalQueryTrueResidualForestTiltedSigned
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestTiltedMarginal (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (A C : X→ℝ) (x : X) :=
  w x*A x*forestKernelApply H P C x / forestWeightedPair H w P A C

theorem forest_tilt_pair_marginal_exact (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C u : X→ℝ) (hZ : forestWeightedPair H w P A C≠0) :
    forestWeightedPair H w P (fun x=>A x*u x) C =
      forestWeightedPair H w P A C*forestExpect H (forestTiltedMarginal H w P A C) u := by
  let Z := forestWeightedPair H w P A C
  change _ = Z * ∑ x ∈ H, (w x*A x*forestKernelApply H P C x / Z)*u x
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  change w x * (A x*u x*forestKernelApply H P C x) = _
  field_simp [show Z≠0 from hZ]
  ring

theorem forest_tilt_construct_means (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C : X→ℝ)
    (hw : ∀ x∈H,0≤w x) (hw1 : ∑ x ∈ H,w x=1)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hP1 : ∀ x∈H,∑ y ∈ H,P x y=1)
    (hA : ∀ x∈H,1/2≤A x ∧ A x≤2) (hC : ∀ x∈H,1/2≤C x ∧ C x≤2) :
    let Z := forestWeightedPair H w P A C
    (1/4≤Z ∧ Z≤4) ∧ ∀ x∈H, w x≤16*forestTiltedMarginal H w P A C x := by
  dsimp only
  let Z := forestWeightedPair H w P A C
  have hR : ∀ x∈H,1/2≤forestKernelApply H P C x ∧ forestKernelApply H P C x≤2 := by
    intro x hx
    have hL : (∑ y ∈ H,P x y*(1/2:ℝ))≤∑ y ∈ H,P x y*C y :=
      sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hC y hy).1 (hP x hx y hy))
    have hU : (∑ y ∈ H,P x y*C y)≤∑ y ∈ H,P x y*2 :=
      sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hC y hy).2 (hP x hx y hy))
    rw [←sum_mul,hP1 x hx,one_mul] at hL hU
    exact ⟨hL,hU⟩
  have hW : ∀ x∈H,1/4≤A x*forestKernelApply H P C x ∧ A x*forestKernelApply H P C x≤4 := by
    intro x hx
    have hL := mul_le_mul (hA x hx).1 (hR x hx).1 (by norm_num : (0:ℝ)≤1/2)
      (by linarith only [(hA x hx).1] : 0≤A x)
    have hU := mul_le_mul (hA x hx).2 (hR x hx).2 (by linarith only [(hR x hx).1] :
      0≤forestKernelApply H P C x) (by norm_num : (0:ℝ)≤2)
    constructor <;> norm_num at hL hU ⊢ <;> assumption
  have hz : 1/4≤Z∧Z≤4 := by
    have hL : (∑ x ∈ H,w x*(1/4:ℝ)) ≤ Z :=
      sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hW x hx).1 (hw x hx))
    have hU : Z ≤∑ x ∈ H,w x*4 :=
      sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hW x hx).2 (hw x hx))
    rw [←sum_mul,hw1,one_mul] at hL hU
    exact ⟨hL,hU⟩
  refine ⟨hz,?_⟩
  intro x hx
  unfold forestTiltedMarginal
  change w x≤16*(w x*A x*forestKernelApply H P C x/Z)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by linarith only [hz.1] : 0<Z)).mpr
  have hh := mul_le_mul_of_nonneg_left (hW x hx).1 (hw x hx)
  have he := mul_le_mul_of_nonneg_left hz.2 (hw x hx)
  nlinarith only [hh,he]

theorem forest_tilt_endpoint_norm (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C u : X→ℝ) (hw : ∀ x∈H,0≤w x)
    (hA : ∀ x∈H,1/2≤A x ∧ A x≤2)
    (hDom : ∀ x∈H,w x≤16*forestTiltedMarginal H w P A C x) :
    forestL2 H w (fun x=>A x*u x) ≤ 8*forestL2 H (forestTiltedMarginal H w P A C) u := by
  have hAbs : ∀ x∈H,|A x|≤2 := fun x hx=>by
    rw [abs_of_nonneg (by linarith only [(hA x hx).1])]
    exact (hA x hx).2
  have hD := forest_l2_weight_domination H w (forestTiltedMarginal H w P A C) u 16 (by norm_num) hDom
  have h4 : Real.sqrt (16:ℝ)=4 := by rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h4] at hD
  exact (forest_l2_mul_bounded H w A u 2 (by norm_num) hw hAbs).trans
    ((mul_le_mul_of_nonneg_left hD (by norm_num)).trans_eq (by ring))

end
end JSP960.CriticalQuery.FixedSample
