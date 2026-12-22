module

public import TrueFourCycleEffectiveArmConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveWalkTarget : ∀ {k : ℕ}, I→(Fin k→I)→I
  | 0,u,_ => u
  | k+1,_,x => x (Fin.last k)

def effectiveWalkStep {k : ℕ} (W : ℝ→Matrix I I ℝ) (u : I) (xs : Fin k→I)
    (j : Fin k) (t : ℝ) : ℝ :=
  W t ((Fin.cons (α := fun _ : Fin (k+1)=>I) u xs) j.castSucc) (xs j)

def effectiveUnrestrictedArm (W : ℝ→Matrix I I ℝ) (k : ℕ) (a b : ℝ) :
    Matrix I I ℝ := fun u v =>
  ∑ x : Fin k→I,if effectiveWalkTarget u x=v then
    effectiveArmOrderedConvolution (effectiveWalkStep W u x) a b else 0

omit [Fintype I] [DecidableEq I] in
theorem effective_target_cons {k : ℕ} (u v : I) (x : Fin k→I) :
    effectiveWalkTarget u (Fin.cons v x)=effectiveWalkTarget v x := by
  cases k
  · rfl
  · rfl

omit [Fintype I] [DecidableEq I] in
theorem effective_walk_step_cons_zero {k : ℕ} (W : ℝ→Matrix I I ℝ)
    (u v : I) (x : Fin k→I) (t : ℝ) :
    effectiveWalkStep W u (Fin.cons v x) 0 t=W t u v := rfl

omit [Fintype I] [DecidableEq I] in
theorem effective_walk_step_cons_succ {k : ℕ} (W : ℝ→Matrix I I ℝ)
    (u v : I) (x : Fin k→I) (j : Fin k) (t : ℝ) :
    effectiveWalkStep W u (Fin.cons v x) j.succ t=effectiveWalkStep W v x j t := rfl

theorem effective_unrestricted_arm_zero (W : ℝ→Matrix I I ℝ) (a b : ℝ) :
    effectiveUnrestrictedArm W 0 a b=1 := by
  ext u v
  by_cases h : u = v <;>
    simp [effectiveUnrestrictedArm,effectiveWalkTarget,effectiveArmOrderedConvolution,Matrix.one_apply,h]

omit [Fintype I] [DecidableEq I] in
theorem effective_arm_walk_step_continuous (W : ℝ→Matrix I I ℝ)
    (hW : Continuous W) {k : ℕ} (u : I) (x : Fin k→I) (j : Fin k) :
    Continuous (effectiveWalkStep W u x j) :=
  (continuous_apply (x j)).comp ((continuous_apply _).comp hW)

theorem effective_unrestricted_arm_succ (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (k : ℕ) (a b : ℝ) (u v : I) :
    effectiveUnrestrictedArm W (k+1) a b u v =
      ∫ t in a..b,(W t*effectiveUnrestrictedArm W k a t) u v := by
  classical
  unfold effectiveUnrestrictedArm
  let D (x : Fin (k+1)→I) :=
    if effectiveWalkTarget u x=v then
      effectiveArmOrderedConvolution (effectiveWalkStep W u x) a b else 0
  calc
    (∑ x,D x) = ∑ z : I,∑ xs : Fin k→I,D (Fin.cons z xs) := by
      calc
        _ = ∑ p : I × (Fin k→I),D (Fin.cons p.1 p.2) :=
          ((Fin.consEquiv (fun _ : Fin (k+1)=>I)).sum_comp D).symm
        _ = _ := Fintype.sum_prod_type (fun p : I × (Fin k→I) => D (Fin.cons p.1 p.2))
    _ = ∑ z : I, ∫ t in a..b, W t u z *
        (∑ xs : Fin k→I,if effectiveWalkTarget z xs=v then
          effectiveArmOrderedConvolution (effectiveWalkStep W z xs) a t else 0) := by
      apply sum_congr rfl
      intro z _
      let F (x : Fin k→I) (t : ℝ) :=
        W t u z * (if effectiveWalkTarget z x=v then
          effectiveArmOrderedConvolution (effectiveWalkStep W z x) a t else 0)
      have hI (x : Fin k→I) : IntervalIntegrable (F x) volume a b := by
        by_cases hx : effectiveWalkTarget z x=v
        · simp only [F,hx,ite_true]
          exact (((continuous_apply z).comp ((continuous_apply u).comp hW)).mul
            (effective_arm_convolution_continuous _ (effective_arm_walk_step_continuous W hW z x) a)).intervalIntegrable a b
        · simp [F,hx,_root_.intervalIntegrable_const]
      have hJ (x : Fin k→I) : D (Fin.cons z x)=∫ t in a..b,F x t := by
        unfold D F
        rw [effective_target_cons]
        by_cases hx : effectiveWalkTarget z x=v
        · simp only [hx,ite_true,effectiveArmOrderedConvolution,effective_walk_step_cons_zero]
          congr 1
        · simp [hx,intervalIntegral.integral_zero]
      simp_rw [hJ]
      rw [←intervalIntegral.integral_finsetSum (fun x _=>hI x)]
      apply intervalIntegral.integral_congr
      intro t _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by
      rw [←intervalIntegral.integral_finsetSum]
      · rfl
      · intro z _
        apply Continuous.intervalIntegrable
        apply Continuous.mul ((continuous_apply z).comp ((continuous_apply u).comp hW))
        apply continuous_finsetSum
        intro x _
        by_cases hx : effectiveWalkTarget z x=v
        · simp only [hx,ite_true]
          exact effective_arm_convolution_continuous _ (effective_arm_walk_step_continuous W hW z x) a
        · simp only [hx,ite_false]
          exact continuous_const

#print axioms effective_unrestricted_arm_succ
end
end JSP960.TrueFourCycle
