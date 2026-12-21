module

public import TrueFourCycleEffectiveUnrestrictedMeetingSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem effective_proxy_unrestricted_two_arrivals_matrix
    (W V : ℝ→Matrix I I ℝ) (C : Matrix I I ℝ) (k l : ℕ) (a b t s : ℝ) (u v : I) :
    (effectiveUnrestrictedArm W k a t*C*(effectiveUnrestrictedArm V l b s)ᵀ) u v =
      ∑ y : Fin l→I, ∑ x : Fin k→I,
        effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t *
        C (effectiveWalkTarget u x) (effectiveWalkTarget v y) *
        effectiveArmOrderedConvolution (effectiveWalkStep V v y) b s := by
  let A := effectiveUnrestrictedArm W k a t
  let B := effectiveUnrestrictedArm V l b s
  change (A*C*Bᵀ) u v = _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  simp_rw [mul_comm ((A*C) u _)]
  unfold B effectiveUnrestrictedArm
  rw [effective_endpoint_bucketed_sum (fun y=>effectiveWalkTarget v y)
    (fun y=>effectiveArmOrderedConvolution (effectiveWalkStep V v y) b s)
    (fun j=>(A*C) u j)]
  apply sum_congr rfl
  intro y _
  rw [Matrix.mul_apply]
  unfold A effectiveUnrestrictedArm
  rw [effective_endpoint_bucketed_sum (fun x=>effectiveWalkTarget u x)
    (fun x=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t)
    (fun i=>C i (effectiveWalkTarget v y)),Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring

#print axioms effective_proxy_unrestricted_two_arrivals_matrix
end
end JSP960.TrueFourCycle
