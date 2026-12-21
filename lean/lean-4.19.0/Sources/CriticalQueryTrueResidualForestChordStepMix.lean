module

public import CriticalQueryTrueResidualForestChordPathAssemble
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Recover the left tilt directly from the actual incoming marginal; the
law after applying the true conditional kernel is its other tilted
marginal. This avoids assuming unrelated independent endpoint laws. -/
theorem forest_chord_actual_step_mix (H : Finset X) (w μ ν : X→ℝ) (P : X→X→ℝ)
    (C v : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1)
    (hw : ∀ x∈H,0<w x) (hw1 : ∑ x∈H,w x=1)
    (hμ1 : ∑ x∈H,μ x=1)
    (hμ : ∀ x∈H, (3/4:ℝ)*w x≤μ x ∧ μ x≤(5/4:ℝ)*w x)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hP1 : ∀ x∈H,∑ y∈H,P x y=1)
    (hDB : ∀ x∈H,∀ y∈H,w x*P x y=w y*P y x)
    (hC : ∀ x∈H, (3/4:ℝ)≤C x ∧ C x≤5/4)
    (hν : ∀ y∈H, ν y=∑ x∈H,μ x*forestTiltedKernel H P C x y)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g)
    (hv : forestExpect H ν v=0) :
    forestExpect H μ (forestKernelApply H (forestTiltedKernel H P C) v)=0 ∧
    forestL2 H μ (forestKernelApply H (forestTiltedKernel H P C) v)≤4352*ω*forestL2 H ν v := by
  let R := forestKernelApply H P C
  let A : X→ℝ := fun x=>μ x/(w x*R x)
  have hR : ∀ x∈H,(3/4:ℝ)≤R x ∧ R x≤5/4 := by
    intro x hx
    constructor
    · have h := sum_le_sum (s:=H) (fun y hy=>mul_le_mul_of_nonneg_left ((hC y hy).1) (hP x hx y hy))
      rw [←sum_mul,hP1 x hx,one_mul] at h
      exact h
    · have h := sum_le_sum (s:=H) (fun y hy=>mul_le_mul_of_nonneg_left ((hC y hy).2) (hP x hx y hy))
      rw [←sum_mul,hP1 x hx,one_mul] at h
      exact h
  have hR0 : ∀ x∈H,0<R x := fun x hx=>lt_of_lt_of_le (by norm_num) (hR x hx).1
  have hA : ∀ x∈H,1/2≤A x ∧ A x≤2 := by
    intro x hx
    have hD := mul_pos (hw x hx) (hR0 x hx)
    constructor
    · apply (le_div_iff₀ hD).mpr
      have h1 := mul_le_mul_of_nonneg_left (hR x hx).2 (hw x hx).le
      nlinarith only [(hμ x hx).1,h1,(hw x hx).le]
    · apply (div_le_iff₀ hD).mpr
      have h1 := mul_le_mul_of_nonneg_left (hR x hx).1 (hw x hx).le
      nlinarith only [(hμ x hx).2,h1,(hw x hx).le]
  have hW : ∀ x∈H,w x*A x*R x=μ x := by
    intro x hx
    dsimp only [A]
    rw [mul_right_comm, mul_div_cancel₀ _ (mul_pos (hw x hx) (hR0 x hx)).ne']
  have hZ : forestWeightedPair H w P A C=1 := by
    unfold forestWeightedPair forestExpect
    calc
      _ = ∑ x∈H,μ x := sum_congr rfl (fun x hx=>by rw [←mul_assoc]; exact hW x hx)
      _ = 1 := hμ1
  have hZ' : forestWeightedPair H w P C A=1 :=
    (forest_weighted_pair_reversal H w P hDB A C).symm.trans hZ
  have hm : ∀ x∈H,forestTiltedMarginal H w P A C x=μ x := by
    intro x hx
    unfold forestTiltedMarginal
    rw [hZ,div_one]
    exact hW x hx
  have hn : ∀ y∈H,forestTiltedMarginal H w P C A y=ν y := by
    intro y hy
    rw [hν y hy]
    unfold forestTiltedMarginal
    rw [hZ',div_one]
    unfold forestKernelApply forestTiltedKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [←hW x hx]
    rw [show w y*C y*(P y x*A x)= (w y*P y x)*A x*C y from by ring,
      ←hDB x hx y hy]
    change _ = w x*A x*R x*(P x y*C y/R x)
    rw [mul_assoc (w x*A x),mul_div_cancel₀ _ (hR0 x hx).ne']
    ring
  have hc : ∀ y∈H,1/2≤C y ∧ C y≤2 := fun y hy=>⟨by linarith [(hC y hy).1],by linarith [(hC y hy).2]⟩
  have he : ∀ f : X→ℝ,forestExpect H (forestTiltedMarginal H w P A C) f=forestExpect H μ f :=
    fun f=>sum_congr rfl (fun x hx=>by rw [hm x hx])
  have he' : ∀ f : X→ℝ,forestExpect H (forestTiltedMarginal H w P C A) f=forestExpect H ν f :=
    fun f=>sum_congr rfl (fun x hx=>by rw [hn x hx])
  have hv' := (he' v).trans hv
  have hstep := forest_tilted_conditional_contract H w P A C v ω hω hω1
    (fun x hx=>(hw x hx).le) hw1 hP hP1 hDB hA hc hOp hv'
  simp only [forestL2,he,he'] at hstep
  have hfun : forestKernelApply H (forestTiltedKernel H P C) v = forestTiltedConditional H P C v :=
    funext (forest_tilted_kernel_apply H P C v)
  rw [hfun]
  exact hstep

end
end JSP960.CriticalQuery.FixedSample
