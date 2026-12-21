module

public import CriticalQueryTrueResidualForestTiltedStep
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestTiltedKernel (H : Finset X) (P : X→X→ℝ) (C : X→ℝ) (x y : X) :=
  P x y*C y/forestKernelApply H P C x

theorem forest_tilted_kernel_apply (H : Finset X) (P : X→X→ℝ) (C v : X→ℝ) (x : X) :
    forestKernelApply H (forestTiltedKernel H P C) v x=forestTiltedConditional H P C v x := by
  unfold forestTiltedConditional forestTiltedKernel
  change (∑ y ∈ H, P x y*C y / forestKernelApply H P C x*v y)=
    (∑ y ∈ H,P x y*(C y*v y))/forestKernelApply H P C x
  rw [sum_div]
  exact sum_congr rfl (fun y hy=>by ring)

theorem forest_tilted_kernel_row (H : Finset X) (P : X→X→ℝ) (C : X→ℝ) (x : X)
    (h : forestKernelApply H P C x≠0) : ∑ y ∈ H,forestTiltedKernel H P C x y=1 := by
  unfold forestTiltedKernel
  rw [←sum_div]
  exact div_self h

def forestPathEval (H : Finset X) (K : ℕ→X→X→ℝ) (f : X→ℝ) : ℕ→X→ℝ
  | 0 => f
  | j+1 => forestKernelApply H (K j) (forestPathEval H K f j)

/-- Inhomogeneous signed contraction through a marked path, using the actual
marginal at each step. No separate independence after forbidding chords. -/
theorem forest_path_centered_contract (H : Finset X) (μ : ℕ→X→ℝ) (K : ℕ→X→X→ℝ)
    (f : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hf : forestExpect H (μ 0) f=0)
    (hK : ∀ j g,forestExpect H (μ j) g=0 →
      forestExpect H (μ (j+1)) (forestKernelApply H (K j) g)=0 ∧
       forestL2 H (μ (j+1)) (forestKernelApply H (K j) g)≤ω*forestL2 H (μ j) g)
    (k : ℕ) :
    forestExpect H (μ k) (forestPathEval H K f k)=0 ∧
      forestL2 H (μ k) (forestPathEval H K f k)≤ω^k*forestL2 H (μ 0) f := by
  induction k with
  | zero => simp [forestPathEval,hf]
  | succ k ih =>
    have hh := hK k (forestPathEval H K f k) ih.1
    refine ⟨hh.1,?_⟩
    change forestL2 H (μ (k+1)) (forestKernelApply H (K k) (forestPathEval H K f k))≤_
    exact hh.2.trans ((mul_le_mul_of_nonneg_left ih.2 hω).trans_eq (by rw [pow_succ']; ring))

theorem forest_path_add_constant (H : Finset X) (K : ℕ→X→X→ℝ)
    (hK : ∀ i x,x∈H → ∑ y ∈ H,K i x y=1)
    (f : X→ℝ) (b : ℝ) (k : ℕ) (x : X) (hx : x∈H) :
    forestPathEval H K (fun y=>f y+b) k x=forestPathEval H K f k x+b := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold forestPathEval forestKernelApply
    have e : (∑ y ∈ H,K k x y*forestPathEval H K (fun y=>f y+b) k y)=
        ∑ y ∈ H,K k x y*(forestPathEval H K f k y+b) := by
      apply sum_congr rfl
      intro y hy
      rw [ih y hy]
    rw [e]
    simp only [mul_add,sum_add_distrib,←sum_mul,hK k x hx,one_mul]

end
end JSP960.CriticalQuery.FixedSample
