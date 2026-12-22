module

public import TrueFourCycleLongInjectivePhasePositiveCube
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

/-- Terms added by extending the genuine total-size triangle into a
rectangle have a factorial envelope at the same accepted horizon.
This is not the original raw-middle charge (already paid separately). -/
theorem longInjective_phase_triangular_tail (S : ℝ) (hS : 0≤S) (K J B : ℕ) :
    (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
      (if B<k+1+a+b then |longInjectiveSignedPhaseAtom S k a b| else 0)) ≤
      (1/2:ℝ)^B*((2*S)*Real.exp (4*S)) := by
  have H (k a b : ℕ) :
      |longInjectiveSignedPhaseAtom S k a b|=
        (1/2:ℝ)^(k+(a+b)+1)*|longInjectiveSignedPhaseAtom (2*S) k a b| := by
    rw [longInjective_phase_atom_abs S hS,longInjective_phase_atom_abs (2*S) (by positivity)]
    unfold longInjectivePhaseTerm
    rw [show (1/2:ℝ)^(k+(a+b)+1)*
          (2^k*((a+b).choose a:ℝ)*((2*S)^(k+(a+b)+1)/(Nat.factorial (k+(a+b)+1):ℝ))) =
        2^k*((a+b).choose a:ℝ)*(((1/2:ℝ)^(k+(a+b)+1)*(2*S)^(k+(a+b)+1))/
          (Nat.factorial (k+(a+b)+1):ℝ)) by ring,←mul_pow,
        show (1/2:ℝ)*(2*S)=S by ring]
  have hT (k a b : ℕ) :
      (if B<k+1+a+b then |longInjectiveSignedPhaseAtom S k a b| else 0) ≤
        (1/2:ℝ)^B*|longInjectiveSignedPhaseAtom (2*S) k a b| := by
    by_cases h : B<k+1+a+b
    · rw [ite_eq_left h,H]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (abs_nonneg _)
    · rw [ite_eq_right h]
      positivity
  calc
    _ ≤ ∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
        (1/2:ℝ)^B*|longInjectiveSignedPhaseAtom (2*S) k a b| :=
      sum_le_sum (fun k _=>sum_le_sum (fun a _=>sum_le_sum (fun b _=>hT k a b)))
    _ = (1/2:ℝ)^B*(∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
        |longInjectiveSignedPhaseAtom (2*S) k a b|) := by simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := longInjective_positive_cube_budget (2*S) (by positivity) K J
      rw [show 2*(2*S)=4*S by ring] at h
      exact h

end
end JSP960.TrueFourCycle
