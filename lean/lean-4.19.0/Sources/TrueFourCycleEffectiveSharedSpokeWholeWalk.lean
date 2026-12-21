module

public import TrueFourCycleEffectiveSharedSpokePathConvolution
public import TrueFourCycleEffectiveUnrestrictedMeetingSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_unrestricted_two_time_meeting_matrix
    (W V : ℝ→Matrix I I ℝ) (C : Matrix I I ℝ) (k l : ℕ)
    (a b t s : ℝ) (u v : I) :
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

theorem effective_spoke_rim_diagonal_entry (R S : Matrix I I ℝ) (d : I→ℝ) (u v : I) :
    (R*Matrix.diagonal d*Sᵀ) u v = ∑ w,R u w*d w*S v w := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

theorem effective_spoke_unrestricted_path_matrix
    (W : ℝ→Matrix I I ℝ) (R S : Matrix I I ℝ) (d : I→ℝ) (k l : ℕ)
    (a b t s : ℝ) (u v : I) :
    (effectiveUnrestrictedArm W k a t*(R*diagonal d*Sᵀ)*
      (effectiveUnrestrictedArm W l b s)ᵀ) u v =
      ∑ y : Fin l→I, ∑ x : Fin k→I, ∑ w : I,
        effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t *
        (R (effectiveWalkTarget u x) w*d w*S (effectiveWalkTarget v y) w) *
        effectiveArmOrderedConvolution (effectiveWalkStep W v y) b s := by
  rw [effective_unrestricted_two_time_meeting_matrix]
  simp_rw [effective_spoke_rim_diagonal_entry,Finset.mul_sum,Finset.sum_mul]

#print axioms effective_spoke_unrestricted_path_matrix
end
end JSP960.TrueFourCycle
